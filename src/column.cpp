// Exact column solver for pairwise software testing.
//
// Finds N valid tests that cover the largest possible number of value pairs. A column holds the values of one
// parameter in all N tests. The solver searches over columns and bounds the pairs that two columns must lose.
//
// Build: g++ -O3 -march=native -std=c++17 -pthread column.cpp -o column   (needs AVX2)
// Usage: column MODEL N [--plain] [--trace] [--no-triples] [--no-repeat] [--no-prices] [--no-split]
//        MODEL is the path of a model without the extensions .model and .constraints.
// Output: "OPT value", one line per test, "END". "UNSAT" means that no valid test exists. Statistics go to stderr.

#include <unordered_map>
#include <cmath>
#include <immintrin.h>
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <functional>
#include <iostream>
#include <map>
#include <numeric>
#include <random>
#include <set>
#include <sstream>
#include <stdexcept>
#include <string>
#include <tuple>
#include <vector>
#ifdef _MSC_VER
#include <intrin.h>
#define __builtin_popcount __popcnt
#define __builtin_ctz _tzcnt_u32
#endif
using namespace std;
using Mask = uint32_t;
using Word = vector<int>;
using Domains = vector<vector<Mask>>;
using Literal = pair<int, Mask>;
using Clause = vector<Literal>;
using Clock = chrono::steady_clock;
static int bit(Mask m) { return (int)__builtin_ctz(m); }
static int pop(Mask m) { return int(__builtin_popcount(m)); }
static Mask one(int j) { return Mask(1) << j; }
static Mask all(int n) { return one(n) - 1; }
static void need(bool b) {
    if (!b) throw runtime_error("invalid model or unsupported size");
}
static double since(Clock::time_point t) { return chrono::duration<double>(Clock::now() - t).count(); }
constexpr int INF = 1000000000;
struct Limit {};
struct Shape {
    Word part;
    int blocks;
    vector<Mask> earlier;
    uint64_t mask = 0;
};
struct Model {
    int n, k, ideal;
    bool wideFirst = false;
    Word d, order;
    vector<Clause> clauses;
    vector<Word> incident;
    vector<vector<Mask>> twins;
    vector<Word> interchangeable;
    vector<Shape> shapes;
    map<Word, int> byShape;
    int best = INF;
    vector<Word> suite;
    bool noPrices = false, noSplit = false, noRepeat = false, plain = false, trace = false, noTri = false;
    long long overloadCuts = 0, repeatCuts = 0, triCuts = 0, jointCuts = 0;
    long long splitNodes = 0, packNodes = 0, liftNodes = 0, bounds = 0, cuts = 0, heur = 0;
    Clock::time_point t0 = Clock::now();
    mt19937 rng{8042359};
    void load(const string& stem, int N) {
        n = N;
        int t;
        ifstream f(stem + ".model");
        need((f >> t >> k) && t == 2 && k >= 1 && k <= 256 && n >= 1 && n <= 30);
        ideal = n * k * (k - 1) / 2;
        d.resize(k);
        Word col, sym;
        for (int i = 0; i < k; i++) {
            need((f >> d[i]) && d[i] > 0 && d[i] <= 30);
            for (int v = 0; v < d[i]; v++) {
                col.push_back(i);
                sym.push_back(v);
            }
        }
        string trailing;
        need(!(f >> trailing));
        ifstream c(stem + ".constraints");
        int m;
        need((c >> m) && m >= 0);
        for (int j = 0; j < m; j++) {
            int len;
            need((c >> len) && len >= 0);
            map<int, Mask> lit;
            bool taut = false;
            for (int a = 0; a < len; a++) {
                char s;
                int b;
                need((c >> s >> b) && (s == '+' || s == '-') && b >= 0 && b < (int)col.size());
                int p = col[b];
                Mask z = one(sym[b]);
                lit[p] |= s == '+' ? z : (all(d[p]) ^ z);
                if (lit[p] == all(d[p])) taut = true;
            }
            if (!taut) clauses.emplace_back(lit.begin(), lit.end());
        }
        need(!(c >> trailing));
        // Failed pair probes. Infer only clauses implied by a propagation
        // contradiction with the two literals fixed in one row.
        if (n >= 6 && n <= 9 && k <= 32 &&
            any_of(clauses.begin(), clauses.end(), [](const Clause& c) { return c.size() >= 3; })) {
            vector<Clause> implied;
            set<pair<int, int>> pairs;
            for (auto& C : clauses)
                if (C.size() >= 3)
                    for (auto i : C)
                        for (auto j : C)
                            if (i.first < j.first) pairs.emplace(i.first, j.first);
            for (auto [p, q] : pairs)
                for (int i = 0; i < d[p]; i++)
                    for (int j = 0; j < d[q]; j++) {
                        auto a = initial();
                        a[p][0] = one(i);
                        a[q][0] = one(j);
                        if (!propagate(a)) implied.push_back({{p, all(d[p]) ^ one(i)}, {q, all(d[q]) ^ one(j)}});
                    }
            clauses.insert(clauses.end(), implied.begin(), implied.end());
        }

        sort(clauses.begin(), clauses.end());
        clauses.erase(unique(clauses.begin(), clauses.end()), clauses.end());
        incident.resize(k);
        twins.resize(k);
        interchangeable.resize(k);
        for (int i = 0; i < (int)clauses.size(); i++)
            for (auto a : clauses[i]) incident[a.first].push_back(i);
        // Accept an exchange only when the entire normalized clause set maps to itself.
        for (int p = 0; p < k; p++) {
            twins[p].resize(d[p]);
            for (int a = 0; a < d[p]; a++)
                for (int b = 0; b < a; b++) {
                    auto work = clauses;
                    for (auto& C : work)
                        for (auto& u : C)
                            if (u.first == p && bool(u.second & one(a)) != bool(u.second & one(b)))
                                u.second ^= one(a) | one(b);
                    sort(work.begin(), work.end());
                    if (work == clauses) twins[p][a] |= one(b);
                }
            for (int q = 0; q < p; q++)
                if (d[p] == d[q]) {
                    auto work = clauses;
                    for (auto& C : work) {
                        for (auto& u : C) u.first = u.first == p ? q : u.first == q ? p : u.first;
                        sort(C.begin(), C.end());
                    }
                    sort(work.begin(), work.end());
                    if (work == clauses) {
                        interchangeable[p].push_back(q);
                        interchangeable[q].push_back(p);
                    }
                }
        }
        // A fixed order is also the reference for lexicographic symmetries.
        vector<int> live;
        for (auto& C : clauses) live.push_back((int)C.size());
        wideFirst = n > 9 || (n >= 6 && count_if(d.begin(), d.end(), [](int x) { return x > 2; }) <= 1);
        vector<int> taken(k);
        while ((int)order.size() < k) {
            int p = -1;
            double top = -1;
            for (int i = 0; i < k; i++)
                if (!taken[i]) {
                    double a = 0;
                    for (int j : incident[i])
                        if (live[j] > 1) a += 1.0 / (live[j] - 1);
                    if (n >= 6 && !wideFirst) a /= d[i];
                    if (wideFirst && d[i] > 2) a += 1000.0 * d[i];
                    a += 1e-4 * d[i];
                    if (a > top) {
                        top = a;
                        p = i;
                    }
                }
            order.push_back(p);
            taken[p] = 1;
            for (int j : incident[p]) --live[j];
        }
    }
    Domains initial() const {
        Domains a(k);
        for (int p = 0; p < k; p++) a[p].assign(n, all(d[p]));
        return a;
    }
    bool propagate(Domains& a) const {
        for (auto& u : a)
            if (find(u.begin(), u.end(), 0) != u.end()) return false;
        bool changed;
        do {
            changed = false;
            for (const auto& C : clauses)
                for (int r = 0; r < n; r++) {
                    int u = -1;
                    Mask z = 0;
                    for (auto [p, m] : C)
                        if (m & a[p][r]) {
                            if (u >= 0) {
                                u = -2;
                                break;
                            }
                            u = p;
                            z = m;
                        }
                    if (u == -1) return false;
                    if (u >= 0 && (a[u][r] & ~z)) {
                        a[u][r] &= z;
                        changed = true;
                    }
                }
        } while (changed);
        return true;
    }
    int shape(const Word& x) {
        int z[31];
        fill(z, z + 31, -1);
        int k0 = 0;
        Word v;
        for (int j : x) {
            if (z[j] < 0) z[j] = k0++;
            v.push_back(z[j]);
        }
        auto it = byShape.emplace(v, (int)shapes.size());
        if (it.second) {
            Shape s{v, k0, {}};
            Mask seen[31]{};
            for (int r = 0; r < n; r++) {
                s.earlier.push_back(seen[v[r]]);
                seen[v[r]] |= one(r);
            }
            if (n <= 9)
                for (int r = 1; r < n; r++) s.mask |= uint64_t(s.earlier[r]) << (8 * (r - 1));
            shapes.push_back(std::move(s));
        }
        return it.first->second;
    }
    int loss(int i, int j) const {
        if (n <= 9) {
            uint64_t x = shapes[i].mask & shapes[j].mask;
            constexpr uint64_t low = 0x7f7f7f7f7f7f7f7fULL;
            uint64_t b = (((x & low) + low) | x) & ~low;
            return pop(Mask(b)) + pop(Mask(b >> 32));
        }
        auto& a = shapes[i].earlier;
        auto& b = shapes[j].earlier;
        int z = 0;
        for (int r = 1; r < n; r++) z += (a[r] & b[r]) != 0;
        return z;
    }
    bool valid(const vector<Word>& x) const {
        for (const auto& C : clauses)
            for (int r = 0; r < n; r++) {
                bool ok = false;
                for (auto [p, m] : C)
                    if (m & one(x[p][r])) {
                        ok = true;
                        break;
                    }
                if (!ok) return false;
            }
        return true;
    }
    int scoreLoss(const vector<Word>& x) const {
        int l = 0;
        for (int i = 0; i < k; i++)
            for (int j = 0; j < i; j++) {
                Mask used[31]{};
                for (int r = 0; r < n; r++) {
                    Mask &a = used[x[i][r]], b = one(x[j][r]);
                    l += (a & b) != 0;
                    a |= b;
                }
            }
        return l;
    }
    void accept(const vector<Word>& x) {
        int l = scoreLoss(x);
        if (l >= best) return;
        if (!valid(x)) throw runtime_error("invalid incumbent");
        suite = x;
        best = l;
        if (trace) cerr << "lower " << ideal - best << " at " << since(t0) << " s\n";
    }
    // A label injection for a partition. Feasibility can stop at the first match.
    template <class F>
    bool labels(int p, const vector<Mask>& a, int id, F fn) {
        const auto& s = shapes[id];
        int b = s.blocks;
        Mask pool[31];
        fill(pool, pool + b, all(d[p]));
        for (int i = 0; i < n; i++) pool[s.part[i]] &= a[i];
        int z[31];
        Word x(n);
        auto go = [&](auto&& self, int j, Mask used) -> bool {
            if (j == b) {
                for (int r = 0; r < n; r++) x[r] = z[s.part[r]];
                return fn(x);
            }
            for (Mask t = pool[j] & ~used; t; t &= t - 1) {
                int v = bit(t);
                // Keep all injections, even on rows with split domains.
                z[j] = v;
                if (self(self, j + 1, used | one(v))) return true;
            }
            return false;
        };
        return go(go, 0, 0);
    }
    map<vector<Mask>, Word> poolCache;
    Word choices(int p, const vector<Mask>& a, bool expanded = false) {
        auto it = poolCache.find(a);
        if (it != poolCache.end()) return it->second;
        Word u(n);
        iota(u.begin(), u.end(), 0);
        Word out;
        auto yes = [](const Word&) { return true; };
        int top = shape(u);
        if (n <= d[p] && labels(p, a, top, yes))
            out.push_back(top);
        else {
            if (n > 14 || (n > 9 && d[p] > 2 && !expanded)) throw Limit();
            // Equal symbols form a partition. Generate each partition once.
            vector<int> test;
            u.assign(n, 0);
            bool uniform = all_of(a.begin(), a.end(), [&](Mask h) { return h == a[0]; });
            int maxB = 0;
            for (auto h : a) maxB |= h;
            maxB = pop(maxB);
            auto gen = [&](auto&& self, int r, int b) -> void {
                if (uniform && b + n - r < maxB) return;
                if (r == n) {
                    int v = shape(u);
                    if (uniform || labels(p, a, v, yes)) test.push_back(v);
                    return;
                }
                for (int x = 0; x < min(maxB, b + 1); x++) {
                    u[r] = x;
                    self(self, r + 1, max(x + 1, b));
                }
            };
            gen(gen, 0, 0);
            for (int i : test) {
                bool dominated = false;
                if (!uniform && shapes[i].blocks < maxB)
                    for (int j : test)
                        if (shapes[j].blocks > shapes[i].blocks) {
                            bool finer = true;
                            for (int r = 1; r < n; r++)
                                if (shapes[j].earlier[r] & ~shapes[i].earlier[r]) {
                                    finer = false;
                                    break;
                                }
                            if (finer) {
                                dominated = true;
                                break;
                            }
                        }
                if (!dominated) out.push_back(i);
            }
        }
        sort(out.begin(), out.end());
        if (poolCache.size() < 12000) poolCache.emplace(a, out);
        return out;
    }

    bool row(const Domains& a, int i, Word& x) {
        if (i == k) return true;
        int p = order[i];
        Word v;
        for (Mask m = a[p][0]; m; m &= m - 1) v.push_back(bit(m));
        shuffle(v.begin(), v.end(), rng);
        for (int z : v) {
            auto b = a;
            fill(b[p].begin(), b[p].end(), one(z));
            x[p] = z;
            if (propagate(b) && row(b, i + 1, x)) return true;
        }
        return false;
    }
    void seed(const Domains& a) {
        vector<Word> x(k, Word(n));
        Word r(k), q(k), o = order;
        for (int run = 0; run < (k < 7 ? 1 : ((n == 6 || n == 7) ? 160 : 12)); run++) {
            for (int t = 0; t < n; t++) {
                if (!row(a, 0, r)) return;
                for (int j = 0; j < k; j++) x[j][t] = r[j];
            }
            accept(x);
            if (best == 0) return;
            if (n > 7) return;
            for (int p = 0; p < k; p++) q[p] = shape(x[p]);
            for (int it = 0; it < 5; it++) {
                shuffle(o.begin(), o.end(), rng);
                for (int p : o) {
                    vector<Mask> ok(n, all(d[p]));
                    for (int c : incident[p])
                        for (int t = 0; t < n; t++) {
                            Mask allow = 0;
                            for (auto [j, m] : clauses[c]) {
                                if (j == p)
                                    allow |= m;
                                else if (m & one(x[j][t])) {
                                    allow = all(d[p]);
                                    break;
                                }
                            }
                            ok[t] &= allow;
                        }
                    Word w = choices(p, ok);
                    shuffle(w.begin(), w.end(), rng);
                    int sc = INF, u = -1;
                    for (int z : w) {
                        int v = 0;
                        for (int j = 0; j < k; j++)
                            if (j != p) v += loss(z, q[j]);
                        if (v < sc) {
                            sc = v;
                            u = z;
                        }
                    }
                    need(u >= 0);
                    q[p] = u;
                    labels(p, ok, u, [&](const Word& y) {
                        x[p] = y;
                        return true;
                    });
                    ++heur;
                }
                accept(x);
                if (best == 0) return;
            }
        }
    }
    struct Bag {
        Word vars, opts;
        int count = 0, start = 0, stop = 0, diagMin = 0, repeat = 255;
        int floorLoss = 0;
        bool exactTail = false;
    };
    struct Relax {
        Model& m;
        const Domains& domains;
        const vector<Word>& x;
        vector<Bag> bags;
        Word ids, orig, assigned, cur, winner, unary, groups;
        vector<Word> between;
        vector<unsigned char> cost;
        vector<Word> scratch, stabilizers;
        // Enumerate the subgroup of permutations fixing all row
        // domain vectors and keep the action on partitions implicit.
        using Perm = array<unsigned char, 9>;
        vector<Perm> permutations;
        unordered_map<uint64_t, int> lookup;
        uint64_t code(int i, const Perm& p) {
            const int* v = m.shapes[ids[i]].part.data();
            unsigned char label[9] = {};
            int k = 0;
            uint64_t out = groups[i];
            for (int r = 0; r < m.n; r++) {
                int z = v[p[r]];
                if (!label[z]) label[z] = ++k;
                out = out * 10 + label[z];
            }
            return out;
        }
        void symmetry() {
            stabilizers.resize(orig.size() + 1);
            if (m.n < 6 || m.n > 9 || width < 20 || m.plain || m.wideFirst) return;
            Perm p{};
            Mask ok[9]{};
            for (int r = 0; r < m.n; r++) {
                p[r] = (unsigned char)r;
                ok[r] = all(m.n);
                for (int t = 0; t < m.n; t++)
                    for (const auto& v : domains)
                        if (v[r] != v[t]) {
                            ok[r] ^= one(t);
                            break;
                        }
            }
            auto gen = [&](auto&& self, int r, Mask used) -> void {
                if (r == m.n) {
                    if (!permutations.empty()) stabilizers[0].push_back(int(permutations.size()));
                    permutations.push_back(p);
                    return;
                }
                for (Mask u = ok[r] & ~used; u; u &= u - 1) {
                    p[r] = (unsigned char)bit(u);
                    self(self, r + 1, used | one(bit(u)));
                }
            };
            gen(gen, 0, 0);
            if (!stabilizers[0].empty()) {
                lookup.reserve(width * 2);
                for (int i = 0; i < width; i++) lookup[code(i, permutations[0])] = i;
            }
        }
        bool canonical(int pos, int i) {
            if (stabilizers[0].empty()) return true;
            auto& next = stabilizers[pos + 1];
            next.clear();
            for (int g : stabilizers[pos]) {
                int j = lookup.at(code(i, permutations[g]));
                if (j < i) return false;
                if (j == i) next.push_back(g);
            }
            return true;
        }

        int width = 0, cap, extra = 0;
        long long startNodes;
        Relax(Model& model, const Domains& a, const vector<Word>& v)
            : m(model), domains(a), x(v), cap(m.best), startNodes(m.packNodes) {}
        // For x blocks in the first partition the corresponding rows
        // make at most sum_b min(x,b) pairs with the other partition.
        // The x largest blocks give the strongest deficit.
        bool compact = false;
        vector<Word> transferred;
        // The x largest blocks meet a partner block of size t in at
        // most min(x,t) different cells. Use the best such lower bound.
        void profiles() {
            compact = true;
            int ng = (int)bags.size();
            vector<Word> sizes, which(ng);
            map<Word, int> bysize;
            Word profile(width);
            for (int i = 0; i < width; i++) {
                auto& t = m.shapes[ids[i]];
                Word v(t.blocks);
                for (int p : t.part) ++v[p];
                sort(v.rbegin(), v.rend());
                auto [it, added] = bysize.emplace(v, int(sizes.size()));
                if (added) sizes.push_back(v);
                int a = groups[i];
                profile[i] = it->second;
                if (find(which[a].begin(), which[a].end(), profile[i]) == which[a].end())
                    which[a].push_back(profile[i]);
            }
            int np = int(sizes.size());
            vector<Word> deficit(np, Word(np));
            for (int p = 0; p < np; p++)
                for (int q = 0; q < np; q++) {
                    int t = 0, x = 0;
                    for (int s : sizes[p]) {
                        t += s;
                        ++x;
                        int z = t;
                        for (int b : sizes[q]) z -= min(x, b);
                        deficit[p][q] = max(deficit[p][q], z);
                    }
                }
            between.assign(ng, Word(ng, INF));
            vector<Word> adj(np, Word(ng * ng));
            for (int a = 0; a < ng; a++)
                for (int b = a; b < ng; b++) {
                    int mn = INF;
                    for (int i : which[a])
                        for (int j : which[b]) mn = min(mn, deficit[i][j]);
                    between[a][b] = between[b][a] = mn;
                    if (a == b) continue;
                    for (int i : which[a]) {
                        int v = INF;
                        for (int j : which[b]) v = min(v, deficit[i][j]);
                        adj[i][a * ng + b] = v - mn;
                    }
                    for (int j : which[b]) {
                        int v = INF;
                        for (int i : which[a]) v = min(v, deficit[i][j] - adj[i][a * ng + b]);
                        adj[j][b * ng + a] = v - mn;
                    }
                }
            transferred.assign(ng, Word(width));
            for (int i = 0; i < width; i++) {
                int a = groups[i];
                auto& bag = bags[a];
                bag.exactTail = false;
                bag.diagMin = between[a][a];
                bag.repeat = min(bag.repeat, m.n - m.shapes[ids[i]].blocks - bag.diagMin);
                for (int b = 0; b < ng; b++) {
                    transferred[b][i] = adj[profile[i]][a * ng + b];
                    unary[i] += transferred[b][i] * bags[b].count;
                }
            }
        }

        inline int c(int i, int j) const {
            if (compact) return m.loss(ids[i], ids[j]) - transferred[groups[i]][j] - transferred[groups[j]][i];
            return cost[size_t(i) * width + j];
        }
        // Optional root certificate, before prepare(). Its small price
        // vectors are over unordered pairs of rows. All loss calculations
        // here use the original partitions, never shifted edge costs.
        struct RootPrices {
            using I = long long;
            static constexpr int Q = 10000;
            static constexpr I S = 2LL * Q * Q;
            using Price = array<double, 36>;
            struct Type {
                int id;
                array<int, 9> cells{};
            };
            struct Pool {
                int from, to, h, d;
            };
            struct Entry {
                I price;
                int id, u;
            };
            struct Edge {
                vector<int> delta;
                vector<unsigned char> loss;
            };
            struct State {
                vector<vector<Entry>> list;
            };
            Model& m;
            int n, b, mask, ne, cut, freeCount = 0;
            int endpoints[512][36]{}, degree[512]{}, weight[512]{}, norm[512]{};
            int binary[512]{};
            double w[512]{}, offset = 0;
            double y0 = 0, umean[512]{};
            I initial = 0;
            vector<Pool> pools;
            vector<Type> types;
            vector<Edge> edges;
            vector<State> states;
            vector<vector<unsigned char>> fixed;
            vector<I> reduced;
            Word unary;
            I effort = 0, transforms = 0, steps = 0, neighbours = 0, tests = 0, prices = 0, branches = 0;
            explicit RootPrices(Model& model) : m(model), n(m.n), cut(m.best) {}
            // Orient binary blocks by smaller cardinality. On a tie the
            // larger mask would improve by flipping just that column.
            // Of all orientations, size-ordered column permutations
            // and row permutations, consider the least sequence of masks.
            // Within rows tied so far, ones occupy the low bits first.
            // A prefix of the least sequence is least for its own columns.
            bool canonical(const Word& v) {
                int d = int(v.size());
                int p[9];
                iota(p, p + d, 0);
                while (next_permutation(p, p + d)) {
                    if (++transforms > 150000000) throw Limit();
                    bool ok = true;
                    for (int i = 0; i < d; i++)
                        if (pop(v[p[i]]) != pop(v[i])) {
                            ok = false;
                            break;
                        }
                    if (!ok) continue;
                    int row[10] = {};
                    for (int i = 0; i < d; i++)
                        for (int k = 0; k < n; k++) row[k] = row[k] * 2 + ((v[p[i]] >> k) & 1);
                    sort(row, row + n, greater<int>());
                    for (int i = 0; i < d; i++) {
                        int z = 0;
                        for (int k = 0; k < n; k++) z |= ((row[k] >> (d - i - 1)) & 1) << k;
                        if (z < v[i]) return false;
                        if (z > v[i]) break;
                    }
                }
                return true;
            }
            vector<Word> fronts() {
                vector<Word> prev(1);
                for (int d = 1; d <= b; d++) {
                    vector<Word> next;
                    for (Word v : prev) {
                        int tie = 0;
                        for (int t : v) tie |= t ^ (t >> 1);
                        int low = v.empty() ? 1 : pop(v.back());
                        int last = v.empty() ? 0 : v.back();
                        v.push_back(0);
                        for (int j = 1; j < mask; j++) {
                            int h = pop(j);
                            if (h < low || 2 * h > n || (h == low && j < last) || ((j >> 1) & ~j & ~tie)) continue;
                            if (2 * h == n && j > (j ^ mask)) continue;
                            v.back() = j;
                            if (canonical(v)) next.push_back(v);
                            if (next.size() > 1000000) throw Limit();
                        }
                    }
                    prev.swap(next);
                }
                return prev;
            }
            bool init(const Domains& a) {
                if (n < 6 || n > 9 || m.k > 32 || cut <= 0 || cut == INF) return false;
                mask = int(all(n));
                ne = n * (n - 1) / 2;
                int count[10] = {}, repr[10] = {};
                for (int p = 0; p < m.k; p++) {
                    for (int t = 1; t < n; t++)
                        if (a[p][t] != a[p][0]) return false;
                    int d = min(n, pop(a[p][0]));
                    if (!d) return false;
                    count[d]++;
                    repr[d] = p;
                }
                b = count[2];
                if (!b || b > 8 || b == m.k) return false;
                // A binary column with a uniform domain admits every
                // two-block partition. The remaining columns also admit
                // every partition of their maximal rank. Further clauses
                // have been relaxed, so refinement can only help.
                for (int d = 1; d <= n; d++)
                    if (count[d]) {
                        int p = repr[d], from = int(types.size());
                        Word opts = m.choices(p, a[p]);
                        if (opts.empty()) return false;
                        for (int j : opts) {
                            auto& s = m.shapes[j];
                            if (s.blocks != d) return false;
                            Type t{};
                            t.id = j;
                            for (int i = 0; i < n; i++) t.cells[s.part[i]] |= 1 << i;
                            if (d == 2) {
                                binary[t.cells[0]] = binary[t.cells[1]] = j;
                            } else
                                types.push_back(t);
                        }
                        if (d == 2) {
                            if (int(opts.size()) != mask / 2) return false;
                            continue;
                        }
                        pools.push_back({from, int(types.size()), count[d], d});
                        freeCount += count[d];
                        offset += 0.5 * count[d] * (n - d);
                    }
                // A weighted row edge in a block of size s gets floor(Q sqrt(2/s)).
                // For a joint class of size r inside blocks s,t, the shared
                // weight is <= Q^2 * C(r,2)*2/sqrt(st) <= Q^2*(r-1).
                for (int a = 1; a <= mask; a++) {
                    int d = pop(a);
                    for (int j = 1, e = 0; j < n; j++)
                        for (int k = 0; k < j; k++, e++)
                            if ((a >> j & 1) && (a >> k & 1)) endpoints[a][degree[a]++] = e;
                    w[a] = d < 2 ? 0 : sqrt(2. / d);
                    weight[a] = int(Q * w[a]);
                    if (weight[a] < 0 || I(weight[a]) * weight[a] * d > S) return false;
                    norm[a] = degree[a] * weight[a] * weight[a];
                }
                int z = int(types.size());
                fixed.resize(mask + 1);
                for (int j = 1; j < mask; j++)
                    if (2 * pop(j) <= n) {
                        fixed[j].resize(z);
                        for (int i = 0; i < z; i++) fixed[j][i] = (unsigned char)m.loss(binary[j], types[i].id);
                    }
                // Start at the average of all balanced partitions. Also
                // certify its constant price against the cheapest unary.
                for (auto p : pools) {
                    Word balanced;
                    for (int i = p.from; i < p.to; i++) {
                        bool ok = true;
                        for (int a : types[i].cells)
                            if (a && (pop(a) < n / p.d || pop(a) > (n + p.d - 1) / p.d)) ok = false;
                        if (ok) balanced.push_back(i);
                    }
                    if (balanced.empty()) return false;
                    for (int a : types[balanced[0]].cells) y0 += p.h * degree[a] * w[a] / ne;
                    for (int j = 1; j < mask; j++)
                        if (!fixed[j].empty()) {
                            I v = 0;
                            for (int i : balanced) v += fixed[j][i];
                            umean[j] += double(p.h * v) / balanced.size();
                        }
                }
                I y = I(round(Q * y0));
                initial = -ne * y * y;
                for (auto p : pools) {
                    I low = 1LL << 60;
                    for (int i = p.from; i < p.to; i++) {
                        I v = 0;
                        for (int a : types[i].cells) v += 2 * y * degree[a] * weight[a] - norm[a];
                        low = min(low, v);
                    }
                    initial += p.h * low;
                }
                unary.resize(z);
                edges.resize(z);
                reduced.resize(z);
                states.resize(freeCount + 1);
                for (auto& v : states) v.list.resize(pools.size());
                return true;
            }
            template <class F>
            static F total(const F* f, const Type& t, int d) {
                auto& a = t.cells;
                if (d == 3) return f[a[0]] + f[a[1]] + f[a[2]];
                if (d == 4) return f[a[0]] + f[a[1]] + f[a[2]] + f[a[3]];
                F v = 0;
                for (int i = 0; i < d; i++) v += f[a[i]];
                return v;
            }
            double square(const Price& x) const {
                double s = 0;
                for (int i = 0; i < ne; i++) s += x[i] * x[i];
                return s;
            }
            // Frank-Wolfe proposes a supporting plane. Only the subsequent
            // signed 64-bit recomputation can rule out an improvement.
            Price propose(int cost, double current) {
                Price y{}, best{};
                double high = -1e30;
                for (int e = 0; e < ne; e++) y[e] = y0;
                for (int it = 0; it < 65; it++) {
                    effort += types.size();
                    if (effort > 20000000000LL) throw Limit();
                    double f[512] = {};
                    for (int a = 1; a <= mask; a++) {
                        double v = 0;
                        for (int l = 0; l < degree[a]; l++) v += y[endpoints[a][l]];
                        f[a] = v * w[a];
                    }
                    Price dir{};
                    for (int e = 0; e < ne; e++) dir[e] = -y[e];
                    double lower = cost - offset - 0.5 * square(y), gap = current + square(y), proposal = 0;
                    for (auto p : pools) {
                        double low = 1e30;
                        int k = p.from;
                        for (int i = p.from; i < p.to; i++) {
                            double v = unary[i] + total(f, types[i], p.d);
                            if (v < low) {
                                low = v;
                                k = i;
                            }
                        }
                        lower += p.h * low;
                        gap -= p.h * low;
                        proposal += p.h * unary[k];
                        for (int a : types[k].cells)
                            for (int l = 0; l < degree[a]; l++) dir[endpoints[a][l]] += p.h * w[a];
                    }
                    if (lower > high) {
                        high = lower;
                        best = y;
                    }
                    if (high > cut - .98) break;
                    if (gap < .003) break;
                    double step = min(1., gap / max(1e-9, square(dir)));
                    for (int e = 0; e < ne; e++) y[e] += step * dir[e];
                    current += step * (proposal - current);
                }
                return best;
            }
            // With W_i denoting a column's vector, the exact scaled loss is
            // bound + sum reduced_i + sum delta_ij + ||sum W_i - z||^2.
            // S=2 Q^2, delta_ij=S*loss(i,j)-2<W_i,W_j> >= 0.
            int z[36]{}, loadSum[33][36]{};
            I budget(int cost, const Price& y) {
                I f[512] = {};
                I bound = S * cost;
                for (int e = 0; e < ne; e++) {
                    if (!(abs(y[e]) <= 33)) throw Limit();
                    z[e] = int(round(Q * y[e]));
                    bound -= I(z[e]) * z[e];
                }
                for (int a = 1; a <= mask; a++) {
                    I t = 0;
                    for (int l = 0; l < degree[a]; l++) t += z[endpoints[a][l]];
                    f[a] = 2 * t * weight[a] - norm[a];
                }
                for (auto p : pools) {
                    I low = 1LL << 60;
                    for (int j = p.from; j < p.to; j++) {
                        reduced[j] = S * unary[j] + total(f, types[j], p.d);
                        low = min(low, reduced[j]);
                    }
                    bound += p.h * low;
                    for (int j = p.from; j < p.to; j++) reduced[j] -= low;
                }
                return S * (cut - 1) - bound;
            }
            const Edge& row(int j) {
                auto& e = edges[j];
                if (!e.delta.empty()) return e;
                neighbours += types.size();
                if (neighbours > 50000000) throw Limit();
                e.delta.resize(types.size());
                e.loss.resize(types.size());
                I f[512] = {};
                for (int a : types[j].cells)
                    if (a)
                        for (int b = 1; b <= mask; b++) {
                            int h = pop(a & b);
                            f[b] += I(h) * (h - 1) * weight[a] * weight[b];
                        }
                for (auto p : pools)
                    for (int i = p.from; i < p.to; i++) {
                        int c = m.loss(types[j].id, types[i].id);
                        e.loss[i] = (unsigned char)c;
                        I v = S * c - total(f, types[i], p.d);
                        if (v < 0 || v > 2000000000) throw Limit();
                        e.delta[i] = int(v);
                    }
                return e;
            }
            // Select the least current (price,id) in this bag. Restrict
            // its remaining copies before updating prices. The sum of
            // reduced prices and residual edge costs must fit the budget.
            bool search(int pos, int a, int h, I budgetLeft, int cost) {
                if (++steps > 20000000) throw Limit();
                auto& s = states[pos].list;
                auto& t = states[pos + 1].list;
                int k = int(pools.size());
                I tail = 0;
                int raw = 0;
                for (int i = a; i < k; i++) {
                    if (s[i].empty()) return true;
                    int u = INF;
                    I p = 1LL << 60;
                    for (auto j : s[i]) {
                        u = min(u, j.u);
                        p = min(p, j.price);
                    }
                    int r = i == a ? h : pools[i].h;
                    raw += r * u;
                    if (i != a) tail += r * p;
                }
                if (cost + raw >= cut || tail > budgetLeft) return true;
                if (pos + 1 == freeCount) {
                    for (auto j : s[a])
                        if (j.price <= budgetLeft && cost + j.u < cut) return false;
                    return true;
                }
                for (auto j : s[a]) {
                    if (h * j.price + tail > budgetLeft) continue;
                    // Agreement overload. If a row pair already has
                    // more weight than its price, future columns cannot undo
                    // it. Test all overlapping triples (and longer prefixes).
                    I overload = 0;
                    if (!m.noTri) {
                        int* w = loadSum[pos + 1];
                        copy_n(loadSum[pos], ne, w);
                        for (int a : types[j.id].cells)
                            for (int r = 0; r < degree[a]; r++) w[endpoints[a][r]] += weight[a];
                        if (pos >= 2)
                            for (int r = 0; r < ne; r++) {
                                I x = max(0, w[r] - z[r]);
                                overload += x * x;
                            }
                        if (h * j.price + tail + overload > budgetLeft) {
                            ++m.overloadCuts;
                            continue;
                        }
                    }
                    const Edge& e = row(j.id);
                    I lower = 0, avail = budgetLeft - j.price;
                    int rest = 0, room = cut - 1 - cost - j.u;
                    bool skip = false;
                    for (int i = a; i < k; i++) {
                        int r = i == a ? h - 1 : pools[i].h;
                        if (!r) continue;
                        effort += s[i].size();
                        if (effort > 20000000000LL) throw Limit();
                        t[i].clear();
                        I low = 1LL << 60;
                        int best = INF;
                        I edgeLimit = avail - lower - overload;
                        if (i == a) edgeLimit -= tail + (r - 1) * j.price;
                        for (auto z : s[i]) {
                            if (i == a && (z.price < j.price || (z.price == j.price && z.id < j.id))) continue;
                            z.price += e.delta[z.id];
                            if (z.price > edgeLimit) continue;
                            z.u += e.loss[z.id];
                            if (z.u > room - rest) continue;
                            t[i].push_back(z);
                            low = min(low, z.price);
                            best = min(best, z.u);
                        }
                        if (t[i].empty()) {
                            skip = true;
                            break;
                        }
                        lower += r * low;
                        rest += r * best;
                        if (overload + lower + (i == a ? tail : 0) > avail || rest > room) {
                            skip = true;
                            break;
                        }
                    }
                    if (skip) continue;
                    int next = a + (h == 1);
                    if (!search(pos + 1, next, h > 1 ? h - 1 : pools[next].h, avail, cost + j.u)) return false;
                }
                return true;
            }
            bool bound(const Word& v) {
                ++tests;
                int cost = 0;
                fill(unary.begin(), unary.end(), 0);
                for (int i = 0; i < b; i++) {
                    for (int j = 0; j < i; j++) cost += m.loss(binary[v[i]], binary[v[j]]);
                    auto& row = fixed[v[i]];
                    for (int j = 0; j < int(types.size()); j++) unary[j] += row[j];
                }
                int low = cost;
                for (auto p : pools) low += p.h * (*min_element(unary.begin() + p.from, unary.begin() + p.to));
                if (low >= cut || low * S + initial > S * (cut - 1)) return true;
                ++prices;
                double current = 0;
                for (int i : v) current += umean[i];
                I left = budget(cost, propose(cost, current));
                if (left < 0) return true;
                ++branches;
                auto& s = states[0].list;
                for (int i = 0; i < int(pools.size()); i++) {
                    s[i].clear();
                    for (int j = pools[i].from; j < pools[i].to; j++)
                        if (reduced[j] <= left) s[i].push_back({reduced[j], j, unary[j]});
                }
                return search(0, 0, pools[0].h, left, cost);
            }
        };
        bool priceRoot() {
            if (m.plain || m.n < 6 || m.n > 9) return false;
            for (auto& v : x)
                if (!v.empty()) return false;
            RootPrices r(m);
            try {
                if (!r.init(domains)) return false;
                auto fronts = r.fronts();
                if (fronts.empty()) return false;
                bool closed = true;
                for (auto& f : fronts)
                    if (!r.bound(f)) {
                        closed = false;
                        break;
                    }
                m.packNodes += r.tests + r.steps;
                if (m.trace)
                    cerr << "agreement representatives " << fronts.size() << " tested " << r.tests << " priced "
                         << r.prices << " branched " << r.branches << " states " << r.steps << " closed " << closed
                         << " seconds " << since(m.t0) << "\n";
                return closed;
            } catch (const Limit&) {
                m.packNodes += r.tests + r.steps;
                return false;
            } catch (const bad_alloc&) {
                m.packNodes += r.tests + r.steps;
                return false;
            }
        }

        // Small remaining gap, few binary columns. Keep one two-column
        // support graph in the otherwise independent partition relaxation.
        struct Link {
            using U = uint64_t;
            using Byte = unsigned char;
            struct Item {
                U pairs;
                int cost, id;
            };
            struct Pattern {
                U pairs;
                array<int, 10> cells{};
            };
            struct Table {
                int d = 0, sz = 0, low = 0;
                vector<Pattern> v;
                vector<vector<Byte>> values;
                vector<Byte> weight;
                vector<Item> reduced;
                void init(Model& m, const Domains& a, int p) {
                    int n = m.n;
                    d = m.d[p];
                    for (int j : m.choices(p, a[p], true)) {
                        auto& s = m.shapes[j];
                        if (s.blocks != d) throw Limit();
                        Pattern t{};
                        for (int i = 0; i < n; i++) {
                            t.cells[s.part[i]] |= 1 << i;
                            if (i) t.pairs |= U(s.earlier[i]) << (i * (i - 1) / 2);
                        }
                        v.push_back(t);
                    }
                    sz = (int(v.size()) + 31) & ~31;
                    weight.resize(sz);
                    values.resize(1 << (n - 1));
                    for (int i = 1; i < int(values.size()); i++) {
                        auto& cost = values[i];
                        cost.resize(sz, 255);
                        for (int j = 0; j < int(v.size()); j++) {
                            int z = min(n, 2 * d);
                            for (int b : v[j].cells) z -= int((b & i) != 0) + int((b & ~i) != 0);
                            cost[j] = Byte(z);
                        }
                    }
                }
                int price(const Word& v, int mask) {
                    const Byte* col[8];
                    for (int i = 0; i < int(v.size()); i++) col[i] = values[min(v[i], mask ^ v[i])].data();
                    auto mn = _mm256_set1_epi8(char(255));
                    for (int i = 0; i < sz; i += 32) {
                        auto x = _mm256_setzero_si256();
                        for (int j = 0; j < int(v.size()); j++)
                            x = _mm256_adds_epu8(x, _mm256_loadu_si256((const __m256i*)(col[j] + i)));
                        _mm256_storeu_si256((__m256i*)(weight.data() + i), x);
                        mn = _mm256_min_epu8(mn, x);
                    }
                    return low = Relax::minbyte(mn);
                }
                void select(int cap) {
                    reduced.clear();
                    auto z = _mm256_set1_epi8(char(min(254, cap)));
                    for (int i = 0; i < sz; i += 32) {
                        auto x = _mm256_loadu_si256((const __m256i*)(weight.data() + i));
                        unsigned ok = _mm256_movemask_epi8(_mm256_cmpeq_epi8(x, _mm256_min_epu8(x, z)));
                        for (; ok; ok &= ok - 1) {
                            int j = i + bit(ok);
                            reduced.push_back({v[j].pairs, weight[j], j});
                        }
                    }
                }
            };
            Model& m;
            int n, b = 0, room, mask, A = -1, B = -1, floorPair = 0, leaves = 0;
            U hi = 0, lo = 0;
            Table tabs[11];
            Word order, ranks;
            struct Slot {
                int d, low;
                vector<Item> v;
            };
            vector<Slot> other;
            Word pa, pb;
            vector<Word> withBlock;
            U chosen[32]{};
            long long visits = 0, inspected = 0, entered = 0, forests = 0;
            explicit Link(Model& owner) : m(owner), n(m.n), mask(int(all(n))) {}
            int base(int d, int e) const { return max(0, n - d * e); }
            int deficit(U a, U b) const {
                U x = a & b, y = (((x & lo) + lo) | x) & hi;
                return pop(Mask(y)) + pop(Mask(y >> 32));
            }
            // At most deg[i] different partners for the label of a
            // block. Sorted sizes and degrees minimize total excess.
            int penalty(const Pattern& p, const Word& deg) {
                Word w;
                for (int t : p.cells)
                    if (t) w.push_back(pop(t));
                sort(w.begin(), w.end());
                int v = 0;
                for (int i = 0; i < int(w.size()); i++) v += max(0, w[i] - deg[i]);
                return max(floorPair, v);
            }
            bool prepare(const Domains& a) {
                auto& ds = m.d;
                for (int p = 0; p < m.k; p++) {
                    if (ds[p] < 2 || ds[p] > n || a[p][0] != all(ds[p])) return false;
                    b += (ds[p] == 2);
                }
                if (!b || b > 5) return false;
                room = m.best - 1;
                for (int p = 0; p < m.k; p++)
                    for (int q = 0; q < p; q++) room -= base(ds[p], ds[q]);
                if (room < 0 || room > 30) return false;
                Word dega, degb;
                for (int p = 0; p < m.k; p++)
                    if (ds[p] > 2)
                        for (int q = 0; q < m.k; q++)
                            if (ds[q] > 2 && p != q && ds[p] * ds[q] >= n) {
                                int s = ds[p], t = ds[q];
                                Word graph(s, all(t)), right(t);
                                for (auto& C : m.clauses)
                                    if (C.size() == 2 && C[0].first == min(p, q) && C[1].first == max(p, q)) {
                                        int r = C[0].first == p ? 0 : 1;
                                        for (int u = 0; u < s; u++)
                                            if (!(C[r].second & one(u))) graph[u] &= C[1 - r].second;
                                    }
                                int edges = 0;
                                for (int v : graph)
                                    for (int j = 0; j < t; j++)
                                        if (v & one(j)) {
                                            right[j]++;
                                            edges++;
                                        }
                                bool mutual = false;
                                int h = 0;
                                for (int& v : graph) {
                                    if (pop(v) == 1) {
                                        ++h;
                                        if (right[bit(v)] == 1) mutual = true;
                                    }
                                    v = pop(v);
                                }
                                if (!mutual) continue;
                                int loss = max(0, n - edges);
                                // An unused label reduces rank by at least one. The
                                // linked pair also loses at least n minus its support.
                                auto required = [&](int l, int r) {
                                    int v = max(loss, base(ds[l] - 1, ds[r]));
                                    for (int i = 0; i < m.k; i++)
                                        if (i != l && i != r) v += base(ds[l] - 1, ds[i]) - base(ds[l], ds[i]);
                                    return v > room;
                                };
                                if (!required(p, q) || !required(q, p)) continue;
                                if (A < 0 || make_pair(loss, h) > make_pair(floorPair, leaves)) {
                                    A = p;
                                    B = q;
                                    floorPair = loss;
                                    leaves = h;
                                    dega = graph;
                                    degb = right;
                                }
                            }
                if (A < 0 || floorPair > room) return false;
                sort(dega.begin(), dega.end());
                sort(degb.begin(), degb.end());
                for (int j = 1; j < n; j++) hi |= 1ULL << (j * (j + 1) / 2 - 1);
                lo = ((1ULL << (n * (n - 1) / 2)) - 1) ^ hi;
                for (int p = 0; p < m.k; p++)
                    if (ds[p] > 2) {
                        int d = ds[p];
                        if (!tabs[d].d) {
                            tabs[d].init(m, a, p);
                            ranks.push_back(d);
                        }
                        if (p != A && p != B) other.push_back({d, 0, {}});
                        order.push_back(d);
                    }
                sort(ranks.begin(), ranks.end(), [&](int x, int y) { return abs(n - 2 * x) < abs(n - 2 * y); });
                A = ds[A];
                B = ds[B];
                for (auto& t : tabs[A].v) pa.push_back(penalty(t, dega));
                for (auto& t : tabs[B].v) pb.push_back(penalty(t, degb));
                withBlock.resize(mask + 1);
                return true;
            }
            // After selecting both endpoints, exact enumeration with a
            // unary reserve for every later column. Each interaction is
            // charged once, when its second endpoint is chosen.
            bool rest(int depth, int left) {
                ++visits;
                if (depth == int(other.size())) return false;
                auto& s = other[depth];
                left += s.low;
                for (auto& x : s.v)
                    if (x.cost <= left) {
                        int v = left - x.cost - deficit(chosen[0], x.pairs) + base(s.d, B);
                        for (int i = 0; i < depth && v >= 0; i++)
                            v -= deficit(chosen[1 + i], x.pairs) - base(s.d, other[i].d);
                        if (v >= 0) {
                            chosen[depth + 1] = x.pairs;
                            if (!rest(depth + 1, v)) return false;
                        }
                    }
                return true;
            }
            bool examine(int budget, int free) {
                for (int d : ranks) tabs[d].select(tabs[d].low + free - floorPair);
                auto& ta = tabs[A];
                auto& tb = tabs[B];
                for (auto& q : tb.reduced)
                    for (int u : tb.v[q.id].cells)
                        if (u) withBlock[u].push_back(q.id);
                for (auto p : ta.reduced) {
                    int left = budget - p.cost;
                    int slack = free + ta.low - p.cost;
                    if (slack < pa[p.id]) continue;
                    ++entered;
                    int remain = left - tb.low - pa[p.id];
                    for (auto& z : other) remain -= tabs[z.d].low;
                    bool valid = true;
                    for (auto& z : other) {
                        int mn = INF;
                        z.v.clear();
                        auto& t = tabs[z.d];
                        int limit = remain + t.low;
                        for (auto x : t.reduced)
                            if (x.cost <= limit) {
                                x.cost += deficit(p.pairs, x.pairs) - base(A, z.d);
                                if (x.cost <= limit) {
                                    mn = min(mn, x.cost);
                                    z.v.push_back(x);
                                }
                            }
                        if (mn > limit) {
                            valid = false;
                            break;
                        }
                        z.low = mn;
                        remain += t.low - mn;
                        left -= mn;
                    }
                    if (!valid) continue;
                    sort(other.begin(), other.end(), [](auto& u, auto& v) { return u.v.size() < v.v.size(); });
                    auto& t = ta.v[p.id];
                    // Full use makes a mutual degree-one edge a common
                    // block, and every other leaf needs a contained block.
                    for (int u : t.cells)
                        if (u)
                            for (int j : withBlock[u]) {
                                if (tb.weight[j] + max(pa[p.id], pb[j]) > left) continue;
                                auto& q = tb.v[j];
                                int gap = left - tb.weight[j] - deficit(p.pairs, q.pairs);
                                if (gap < 0) continue;
                                int sub = 0;
                                for (int x : t.cells)
                                    if (x) {
                                        for (int y : q.cells)
                                            if ((x & y) == x) {
                                                ++sub;
                                                break;
                                            }
                                    }
                                if (sub < leaves) continue;
                                chosen[0] = q.pairs;
                                if (!rest(0, gap)) return false;
                            }
                }
                for (auto& q : tb.reduced)
                    for (int u : tb.v[q.id].cells)
                        if (u) withBlock[u].clear();
                return true;
            }
            bool bound(const Word& v) {
                ++inspected;
                if (m.trace && inspected % 50000 == 0)
                    cerr << "pass " << inspected << " starts " << entered << " visits " << visits << " time "
                         << since(m.t0) << "\n";
                int available = room;
                for (int i = 0; i < b; i++)
                    for (int j = 0; j < i; j++) {
                        int x = v[i], y = v[j];
                        available -= !(x & y) + !(x & ~y) + !(y & ~x) + !((x | y) ^ mask);
                    }
                int gap = available;
                int floor[11]{}, tree = 0, fixed = 0;
                for (int d : ranks)
                    for (int t : v) {
                        int h = pop(t);
                        floor[d] += min(n, 2 * d) - min(d, h) - min(d, n - h);
                    }
                for (int d : order) gap -= floor[d];
                if (gap < floorPair) return true;
                // Select a tree inside each value block. Each tree edge
                // monochromatic in a binary costs one unit. An edge shared
                // by two trees costs another unit on their column pair.
                if (!m.noTri) {
                    bool skip = true;
                    for (int d : order) {
                        if (d == B && skip) {
                            skip = false;
                            continue;
                        }
                        if (2 * d >= n) {
                            tree += n - d;
                            fixed += floor[d];
                        }
                    }
                    if (tree) {
                        int cnt[40] = {};
                        for (int i = 0; i < n; i++)
                            for (int j = 0; j < i; j++) {
                                int w = 0;
                                for (int x : v) w += !(((x >> i) ^ (x >> j)) & 1);
                                cnt[w]++;
                            }
                        int z = 0;
                        for (int w = 0; tree; w++) {
                            int take = min(tree, cnt[w]);
                            z += w * take;
                            tree -= take;
                            cnt[w + 1] += take;
                        }
                        if (gap + fixed - z < floorPair) {
                            ++forests;
                            return true;
                        }
                    }
                }
                for (int d : ranks) {
                    gap -= (tabs[d].price(v, mask) - floor[d]) * int(count(order.begin(), order.end(), d));
                    if (gap < floorPair) return true;
                }
                return examine(available, gap);
            }
        };
        bool linkRoot() {
            if (m.n < 7 || m.n > 10 || m.k > 16 || m.best == INF || m.best == 0) return false;
            Link link(m);
            try {
                if (!link.prepare(domains)) return false;
                RootPrices generator(m);
                generator.b = link.b;
                generator.mask = link.mask;
                auto reps = generator.fronts();
                if (reps.empty()) return false;
                bool done = true;
                for (auto& v : reps)
                    if (!link.bound(v)) {
                        done = false;
                        break;
                    }
                m.packNodes += link.visits + link.entered + link.inspected;
                if (m.trace)
                    cerr << "link representatives " << link.inspected << " forest " << link.forests << " candidates "
                         << link.entered << " states " << link.visits << " done " << done << " time " << since(m.t0)
                         << "\n";
                return done;
            } catch (const Limit&) {
                return false;
            }
        }

        void prepare() {
            map<Word, Word> grouped;
            for (int p : m.order) {
                if (!x[p].empty())
                    assigned.push_back(m.shape(x[p]));
                else
                    grouped[m.choices(p, domains[p])].push_back(p);
            }
            for (auto& kv : grouped) {
                auto& v = kv.second;
                need(!kv.first.empty());
                Bag b;
                b.opts = kv.first;
                b.vars = v;
                b.count = int(v.size());
                b.exactTail = true;
                int base = INF;
                for (int i = 0; i < (int)b.opts.size() && b.exactTail; i++)
                    for (int j = 0; j < i; j++) {
                        int z = m.loss(b.opts[i], b.opts[j]);
                        if (base == INF) base = z;
                        if (z != base) {
                            b.exactTail = false;
                            break;
                        }
                    }
                bags.push_back(b);
            }
            sort(bags.begin(), bags.end(), [&](const Bag& a, const Bag& b) {
                if (front) {
                    int x = m.d[a.vars[0]], y = m.d[b.vars[0]];
                    return x != y ? x > y : a.opts.size() < b.opts.size();
                }
                if ((a.opts.size() == 1) != (b.opts.size() == 1)) return a.opts.size() == 1;
                if (a.exactTail != b.exactTail) return !a.exactTail;
                if (a.count == 1 || b.count == 1) {
                    if (a.count != b.count) return a.count > b.count;
                }
                if (a.count != b.count) return a.count < b.count;
                return a.opts.size() < b.opts.size();
            });
            for (int a = 0; a < (int)bags.size(); a++) {
                Bag& b = bags[a];
                b.start = int(ids.size());
                for (int id : b.opts) {
                    ids.push_back(id);
                    groups.push_back(a);
                    int u = 0;
                    for (int s : assigned) u += m.loss(s, id);
                    unary.push_back(u);
                }
                b.stop = int(ids.size());
                for (int j : b.vars) orig.push_back(j);
            }
            width = int(ids.size());
            if (width > 22500) throw Limit();
            if (width >= 700 && !m.plain && m.n <= 9) {
                profiles();
                for (int i = 0; i < (int)assigned.size(); i++)
                    for (int j = 0; j < i; j++) extra += m.loss(assigned[i], assigned[j]);
                // Even when we refine both partitions, the original pair
                // still loses N-allowed. Apply only to an entire future bag.
                if (front)
                    for (auto& g : bags)
                        for (auto& C : m.clauses)
                            if (C.size() == 2) {
                                int p = C[0].first, q = C[1].first;
                                if (find(g.vars.begin(), g.vars.end(), p) == g.vars.end() ||
                                    find(g.vars.begin(), g.vars.end(), q) == g.vars.end())
                                    continue;
                                int allowed =
                                    m.d[p] * m.d[q] - (m.d[p] - pop(C[0].second)) * (m.d[q] - pop(C[1].second));
                                g.floorLoss = max(g.floorLoss, m.n - allowed - g.diagMin);
                            }
                scratch.resize(orig.size() + 1);
                cur.resize(orig.size());
                symmetry();
                return;
            }
            cost.resize(size_t(width) * width);
            between.assign(bags.size(), Word(bags.size(), INF));
            for (int i = 0; i < width; i++)
                for (int j = 0; j <= i; j++) {
                    int v = m.loss(ids[i], ids[j]);
                    cost[i * width + j] = cost[j * width + i] = (unsigned char)v;
                    int a = groups[i], b = groups[j];
                    between[a][b] = between[b][a] = min(between[a][b], v);
                }
            for (int i = 0; i < (int)bags.size(); i++) {
                auto& b = bags[i];
                b.diagMin = between[i][i];
                for (int j = b.start; j < b.stop; j++) b.repeat = min(b.repeat, c(j, j) - b.diagMin);
                for (int j = b.start; j < b.stop; ++j)
                    for (int l = j + 1; l < b.stop && b.exactTail; l++)
                        if (c(j, l) != b.diagMin) b.exactTail = false;
            }
            for (int i = 0; i < (int)assigned.size(); i++)
                for (int j = 0; j < i; j++) extra += m.loss(assigned[i], assigned[j]);
            // Transfer irreducible row and then column excesses to unary
            // costs. The count of each other bag is fixed. Subtract the
            // transferred amount from each edge so no cost is counted twice.
            if (m.n >= 6 && !m.plain)
                for (int a = 0; a < (int)bags.size(); a++)
                    for (int b = a + 1; b < (int)bags.size(); b++) {
                        auto shift = [&](int a, int b) {
                            for (int i = bags[a].start; i < bags[a].stop; ++i) {
                                int lo = INF;
                                for (int j = bags[b].start; j < bags[b].stop; ++j) lo = min(lo, c(i, j));
                                int diff = lo - between[a][b];
                                unary[i] += diff * bags[b].count;
                                if (diff)
                                    for (int j = bags[b].start; j < bags[b].stop; ++j) {
                                        cost[i * width + j] -= diff;
                                        cost[j * width + i] -= diff;
                                    }
                            }
                        };
                        shift(a, b);
                        shift(b, a);
                    }
            scratch.resize(orig.size() + 1);
            cur.resize(orig.size());
            symmetry();
        }

        // Equal-type pairs carry an extra loss for each pair of repeats.
        int within(int a, int lo, int num, Word& v, bool take = false, int pos = 0) {
            auto& g = bags[a];
            int base = g.diagMin;
            int lower = base * num * (num - 1) / 2;
            if (num == 0) return 0;
            if (lo + 1 == g.stop) {
                if (take) fill(cur.begin() + pos, cur.begin() + pos + num, lo);
                return unary[lo] * num + c(lo, lo) * num * (num - 1) / 2;
            }
            if (!take && (num == 1 || m.plain))
                return lower + num * (*min_element(unary.begin() + lo, unary.begin() + g.stop));
            v.assign(g.stop - lo, 0);
            for (int r = 0; r < num; r++) {
                int best = INF, who = lo;
                for (int j = lo; j < g.stop; j++) {
                    int z = unary[j] + (c(j, j) - base) * v[j - lo];
                    if (z < best) {
                        best = z;
                        who = j;
                    }
                }
                lower += best;
                ++v[who - lo];
                if (take) cur[pos + r] = who;
            }
            return lower;
        }
        void dfs(int a, int lo, int rem, int pos, int val, bool limit) {
            ++m.packNodes;
            if (limit && m.packNodes - startNodes > (assigned.empty() ? 200000000 : 4000000)) throw Limit();
            if (val >= cap) return;
            if (a == (int)bags.size()) {
                cap = val;
                winner = cur;
                return;
            }
            Word& buf = scratch[pos];
            auto& g = bags[a];
            if (a + 1 == (int)bags.size() && g.exactTail && !m.plain) {
                int v = val + within(a, lo, rem, buf, true, pos);
                if (v < cap) {
                    cap = v;
                    winner = cur;
                }
                return;
            }
            int lb = val;
            for (int i = a; i < (int)bags.size(); i++) {
                int u = i == a ? rem : bags[i].count;
                lb += within(i, i == a ? lo : bags[i].start, u, buf);
                for (int j = i + 1; j < (int)bags.size(); j++) lb += between[i][j] * u * bags[j].count;
                if (lb >= cap) return;
            }
            int ceiling = INF;
            if (g.stop - lo >= 6) {
                int whole = within(a, lo, rem, buf);
                int less = within(a, lo, rem - 1, buf);
                ceiling = cap - lb + whole - less - (rem - 1) * g.diagMin;
            }
            int pivot = int(min_element(unary.begin() + lo, unary.begin() + g.stop) - unary.begin());
            for (int offset = -1; offset < g.stop - lo; offset++) {
                int i = offset == -1 ? pivot : lo + offset;
                if (offset >= 0 && i == pivot) continue;
                if (unary[i] >= ceiling) continue;
                int l = val + unary[i];
                if (l >= cap) continue;
                if (!canonical(pos, i)) continue;
                cur[pos] = i;
                int from = rem == 1 ? g.stop : i;

                for (int j = from; j < width; j++) unary[j] += c(i, j);
                if (rem == 1)
                    dfs(a + 1, from, a + 1 < (int)bags.size() ? bags[a + 1].count : 0, pos + 1, l, limit);
                else
                    dfs(a, i, rem - 1, pos + 1, l, limit);
                for (int j = from; j < width; j++) unary[j] -= c(i, j);
                if (cap <= lb) return;
            }
        }
        // Residual search. Subtract one bag-pair minimum per edge.
        // The byte kernel is used only below a strict residual cutoff <= 255.
        using Byte = unsigned char;
        using V = __m256i;
        static V load(const Byte* p) { return _mm256_loadu_si256((const V*)p); }
        static void put(Byte* p, V x) { _mm256_storeu_si256((V*)p, x); }
        static V splat(int z) { return _mm256_set1_epi8(char(z)); }
        static int minbyte(V z) {
            __m128i t = _mm_min_epu8(_mm256_castsi256_si128(z), _mm256_extracti128_si256(z, 1));
            t = _mm_min_epu8(t, _mm_srli_si128(t, 8));
            t = _mm_min_epu8(t, _mm_srli_si128(t, 4));
            t = _mm_min_epu8(t, _mm_srli_si128(t, 2));
            return _mm_cvtsi128_si32(_mm_min_epu8(t, _mm_srli_si128(t, 1))) & 255;
        }
        int stride;
        Word off;
        vector<Byte> tab, basecost;
        vector<long long> levels;
        long long visits = 0;
        vector<vector<Byte>> lazy;
        const Byte* edge(int i) {
            if (!compact) return tab.data() + size_t(i) * stride;
            auto& t = lazy[i];
            if (t.empty()) {
                t.assign(stride, 255);
                int a = groups[i];
                for (int g = a; g < (int)bags.size(); g++) {
                    const auto& b = bags[g];
                    if (g == a && b.count == 1) continue;
                    int v = between[a][g] + transferred[g][i];
                    for (int j = b.start; j < b.stop; j++)
                        t[off[g] + j - b.start] = Byte(m.loss(ids[i], ids[j]) - v - transferred[a][j]);
                }
            }
            return t.data();
        }

        bool front = false;
        bool projected = false;
        bool fast(bool limited) {
            int v = extra;
            for (int i = 0; i < (int)bags.size(); i++) {
                int h = bags[i].count;
                v += h * (h - 1) / 2 * between[i][i];
                for (int j = 0; j < i; j++) v += h * bags[j].count * between[i][j];
            }
            if (v >= cap) return true;
            if (cap - v > 255) return false;
            stride = 0;
            off.resize(bags.size() + 1);
            for (int i = 0; i < (int)bags.size(); i++) {
                off[i] = stride;
                stride += 32 * ((int(bags[i].opts.size()) + 31) / 32);
            }
            off.back() = stride;
            levels.assign(orig.size() + 1, 0);
            if (compact)
                lazy.resize(width);
            else
                tab.assign(size_t(width) * stride, 255);
            basecost.assign(size_t(orig.size() + 1) * stride, 255);
            for (int j = 0; j < width; j++) {
                int g = groups[j], r = off[g] + j - bags[g].start;
                basecost[r] = (Byte)min(255, unary[j]);
                if (!compact)
                    for (int i = 0; i < width; i++)
                        tab[size_t(i) * stride + r] = (Byte)(c(i, j) - between[groups[i]][g]);
            }
            scan(0, bags[0].count, 0, v, limited);
            if (m.trace && assigned.empty()) {
                cerr << "levels ";
                for (auto l : levels) cerr << l << " ";
                cerr << "\n";
            }
            return true;
        }
        // At level b+delta, the total shortfall below that price com-
        // prises all possible repeat increments with smaller cost.
        static int sumshort(V z) {
            V w = _mm256_sad_epu8(z, _mm256_setzero_si256());
            auto x = _mm_add_epi64(_mm256_castsi256_si128(w), _mm256_extracti128_si256(w, 1));
            return _mm_cvtsi128_si32(x) + _mm_extract_epi32(x, 2);
        }
        int repeatLB(int a, int n, const Byte* row, int b) {
            int s = bags[a].repeat;
            if (!s || n <= 2 || b >= 248) return 0;
            int gain = 0;
            for (int d = 1; d <= 6; d++) {
                int z = n * d;
                for (int r = off[a]; r < off[a + 1]; r += 32) {
                    V v = load(row + r);
                    for (int k = d; k > 0; k -= s) z -= sumshort(_mm256_subs_epu8(splat(b + k), v));
                    if (z <= gain) break;
                }
                if (z <= gain) break;
                gain = z;
            }
            return gain;
        }

        // Given the pivot i, the updated weight y(j) includes c(i,j).
        // A triple (i,j,k) attains 2*b on its two remaining copies only if
        // both weights are b AND c(j,k)==0. Deleting one endpoint for every
        // unit of excess leaves a clique of minimizing choices. Repetition
        // of a type is allowed if its diagonal vanishes.
        int triangle(int a, int r, const Byte* y, int b, int slack) {
            if (m.noTri || r < 2 || slack >= r - 1 || b >= 255) return 0;
            auto& g = bags[a];
            int first = -1, count = 0, limit = r - slack;
            bool pair = false;
            for (int t = off[a]; t < off[a + 1]; t += 32) {
                unsigned mask = _mm256_movemask_epi8(_mm256_cmpeq_epi8(load(y + t), splat(b)));
                for (; mask; mask &= mask - 1) {
                    int j = g.start + (t - off[a]) + bit(mask);
                    if (c(j, j) == g.diagMin) return 0;
                    if (first < 0)
                        first = j;
                    else if (c(first, j) == g.diagMin)
                        pair = true;
                    if (++count >= limit && pair) return 0;
                }
            }
            // Test all minimizing pairs if the first had no compatible mate.
            if (!pair && count >= 3) {
                for (int j = g.start; j < g.stop && !pair; j++) {
                    int t = off[a] + j - g.start;
                    if (y[t] != b || j == first) continue;
                    const Byte* row = edge(j);
                    for (int l = off[a]; l < off[a + 1]; l += 32) {
                        V z = _mm256_adds_epu8(load(y + l), load(row + l));
                        if (_mm256_movemask_epi8(_mm256_cmpeq_epi8(z, splat(b)))) {
                            pair = true;
                            break;
                        }
                    }
                }
            }
            int delta = r - min(r, pair ? count : 1);
            if (delta > slack) {
                ++m.triCuts;
                if (!pair && count >= 2) ++m.jointCuts;
            }
            return delta;
        }

        // Select the least (updated unary, id) present in the completion.
        // Every copy costs at least that unary; exclude all earlier options
        // before adding this pivot's residual costs to the child.
        void scan(int a, int h, int pos, int val, bool limit) {
            ++m.packNodes;
            ++levels[pos];
            ++visits;
            if (m.trace && visits % 50000000 == 0) {
                cerr << "states " << visits << " cap " << cap << " time " << since(m.t0) << " levels ";
                for (auto l : levels) cerr << l << " ";
                cerr << "\n";
            }
            if (limit && visits > (front       ? 2500000000LL
                                   : projected ? (m.n >= 9 ? 20000000LL : 2000000LL)
                                               : (assigned.empty() ? 120000000LL : 50000000LL)))
                throw Limit();
            if (val >= cap) return;
            Byte *f = basecost.data() + pos * stride, *dst = f + stride;
            auto& g = bags[a];
            int lo = off[a], end = off[a + 1];
            int rem = cap - val - 1;
            int tail = 0;
            for (int j = a + 1; j < (int)bags.size(); j++) {
                V s = splat(255);
                for (int t = off[j]; t < off[j + 1]; t += 32) s = _mm256_min_epu8(s, load(f + t));
                int b = minbyte(s);
                tail += bags[j].count * b;
                if (tail > rem) return;
                if (bags[j].count >= 5) {
                    tail += max(bags[j].floorLoss, m.noRepeat ? 0 : repeatLB(j, bags[j].count, f, b));
                    if (tail > rem) {
                        ++m.repeatCuts;
                        return;
                    }
                }
            }
            if (pos + 1 == (int)orig.size()) {
                V s = splat(255);
                for (int j = lo; j < end; j += 32) s = _mm256_min_epu8(s, load(f + j));
                int b = minbyte(s);
                if (val + b < cap) {
                    cur[pos] = g.start + int(find(f + lo, f + end, b) - (f + lo));
                    cap = val + b;
                    winner = cur;
                }
                return;
            }
            const int ceiling = (rem - tail) / h;
            if (pos && h >= 2) {
                V s = splat(255);
                for (int j = lo; j < end; j += 32) s = _mm256_min_epu8(s, load(f + j));
                int b = minbyte(s), budget = rem - tail - b * h;
                if (budget < 0 || triangle(a, h, f, b, budget) > budget) return;
                if (!m.noRepeat && h >= 5 && repeatLB(a, h, f, b) > budget) {
                    ++m.repeatCuts;
                    return;
                }
            }
            V bound = splat(ceiling);
            for (int j = lo; j < end; j += 32) {
                V y = load(f + j);
                unsigned options = _mm256_movemask_epi8(_mm256_cmpeq_epi8(y, _mm256_min_epu8(y, bound)));
                while (options) {
                    int k = j + bit(options), i = g.start + k - lo;
                    options &= options - 1;
                    int u = f[k];
                    if (val + u * h + tail >= cap) continue;
                    if (!canonical(pos, i)) continue;
                    cur[pos] = i;
                    auto row = edge(i);
                    if (h > 1) {
                        V ux = splat(u), ux1 = splat(u + 1);
                        V s = splat(255);
                        for (int t = lo; t < end; t += 32) {
                            V z = load(f + t);
                            V cutoff = t < j ? ux1 : ux;
                            V ban = _mm256_cmpeq_epi8(_mm256_min_epu8(cutoff, z), cutoff);
                            V w = _mm256_adds_epu8(z, load(row + t));
                            w = _mm256_or_si256(w, _mm256_xor_si256(ban, splat(255)));
                            put(dst + t, w);
                            s = _mm256_min_epu8(s, w);
                        }
                        int b = minbyte(s);
                        int slack = cap - 1 - val - u - tail - (h - 1) * b;
                        if (slack < 0) continue;
                        for (int t = j; t < k; t++)
                            if (f[t] == u) dst[t] = 255;
                    }
                    for (int t = end; t < stride; t += 32) put(dst + t, _mm256_adds_epu8(load(f + t), load(row + t)));
                    if (h > 1)
                        scan(a, h - 1, pos + 1, val + u, limit);
                    else
                        scan(a + 1, bags[a + 1].count, pos + 1, val + u, limit);
                }
            }
        }

        bool realize() {
            auto y = x;
            vector<Word> left(bags.size());
            for (int j : winner) left[groups[j]].push_back(ids[j]);
            Word lookup(m.k, -1);
            for (int j = 0; j < int(bags.size()); j++)
                for (int p : bags[j].vars) lookup[p] = j;
            long long start = m.liftNodes;
            auto go = [&](auto&& self, int i, const Domains& d) -> bool {
                if (++m.liftNodes - start > 5000) return false;
                if (i == m.k) {
                    m.accept(y);
                    return m.best == cap;
                }
                int p = m.order[i], a = lookup[p];
                if (a == -1) return self(self, i + 1, d);
                Word& v = left[a];
                for (int r = 0; r < (int)v.size(); r++) {
                    if (v[r] < 0 || find(v.begin(), v.begin() + r, v[r]) != v.begin() + r) continue;
                    int z = v[r];
                    v[r] = -1;
                    bool done = m.labels(p, d[p], z, [&](const Word& column) {
                        if (m.liftNodes - start > 5000) return true;
                        auto e = d;
                        y[p] = column;
                        for (int t = 0; t < m.n; t++) e[p][t] = one(column[t]);
                        return m.propagate(e) && self(self, i + 1, e);
                    });
                    v[r] = z;
                    if (done) return true;
                }
                return false;
            };
            go(go, 0, domains);
            return m.best == cap;
        }
    };

    // A lower bound on loss is reusable under isomorphism of the relaxation.
    // Choose ANY row order, here by decreasing sizes of fixed column blocks.
    // Each fixed column is then specified by the unordered blocks it occupies.
    // Each unassigned column is specified by its family of label-availability
    // masks (one mask per label). Keep duplicates. Cross-column clauses do
    // not belong to this relaxed problem, hence neither do parameter names.
    map<Word, int> memo;
    Word relaxKey(int h, const Domains& a, const vector<Word>& x) {
        Word rows(n);
        iota(rows.begin(), rows.end(), 0);
        vector<Word> sig(n);
        for (int l = 0; l < h; l++) {
            const Word& v = x[order[l]];
            int size[31]{};
            for (int t : v) size[t]++;
            for (int r = 0; r < n; r++) sig[r].push_back(-size[v[r]]);
        }
        sort(rows.begin(), rows.end(), [&](int i, int j) { return sig[i] < sig[j]; });
        vector<Word> fixed, free;
        for (int p = 0; p < k; p++) {
            Word b(d[p]);
            bool known = !x[p].empty();
            for (int r = 0; r < n; r++) {
                Mask m = known ? one(x[p][rows[r]]) : a[p][rows[r]];
                for (; m; m &= m - 1) b[bit(m)] |= int(one(r));
            }
            sort(b.begin(), b.end());
            b.erase(b.begin(), upper_bound(b.begin(), b.end(), 0));
            (known ? fixed : free).push_back(std::move(b));
        }
        Word key{h};
        for (auto* g : {&fixed, &free}) {
            sort(g->begin(), g->end());
            for (auto& v : *g) {
                key.push_back((int)v.size());
                key.insert(key.end(), v.begin(), v.end());
            }
        }
        return key;
    }

    // If a relaxed optimum has no known feasible lift, fix one full column
    // and propagate again. Global lex minimization justifies all three tests.
    void solve(int depth, const Domains& a, vector<Word>& x) {
        if (!best) return;
        ++splitNodes;
        if (depth == k) {
            accept(x);
            return;
        }
        bool coupled = false;
        for (auto& C : clauses) {
            int u = 0;
            for (auto t : C) u += x[t.first].empty();
            if (u >= 2) {
                coupled = true;
                break;
            }
        }
        if (!(wideFirst && d[order[depth]] > 2)) {
            Word key;
            bool reuse = false;
            if (!plain && n >= 6 && depth > 0 && k <= 32 && memo.size() < 50000) {
                key = relaxKey(depth, a, x);
                auto hit = memo.find(key);
                reuse = hit != memo.end();
                if (reuse && hit->second >= best) {
                    ++cuts;
                    return;
                }
            }
            if (!reuse) try {
                    Relax b(*this, a, x);
                    b.prepare();
                    ++bounds;
                    if (plain || !b.fast(coupled)) b.dfs(0, 0, b.bags[0].count, 0, b.extra, coupled);
                    if (!key.empty()) memo[std::move(key)] = b.cap;
                    if (trace && depth <= 2)
                        cerr << "depth " << depth << " types " << b.width << " upper " << ideal - b.cap << " at "
                             << since(t0) << "\n";
                    if (b.cap >= best || b.realize()) {
                        ++cuts;
                        return;
                    }
                } catch (Limit&) {
                }
        }
        int p = order[depth];
        Word prev(n, -1);
        for (int t = 1; t < n; t++)
            for (int u = t - 1; u >= 0; --u) {
                bool same = true;
                for (int l = 0; l < depth; l++) {
                    auto& z = x[order[l]];
                    if (z[u] != z[t]) {
                        same = false;
                        break;
                    }
                }
                if (same) {
                    prev[t] = u;
                    break;
                }
            }
        Word w(n);
        auto next = [&](auto&& self, int t, Mask used) -> void {
            if (t == n) {
                for (int b : interchangeable[p])
                    if (!x[b].empty() && w < x[b]) return;
                Domains y = a;
                for (int i = 0; i < n; i++) y[p][i] = one(w[i]);
                if (!propagate(y)) return;
                x[p] = w;
                solve(depth + 1, y, x);
                x[p].clear();
                return;
            }
            for (Mask u = a[p][t]; u; u &= u - 1) {
                int z = bit(u);
                if (prev[t] >= 0 && w[prev[t]] > z) continue;
                if (!(used & one(z)) && (twins[p][z] & ~used)) continue;
                w[t] = z;
                self(self, t + 1, used | one(z));
            }
        };
        next(next, 0, 0);
    }
    // Optional after the feasible seed. No bound uses intermediate annealing states.
    void anneal(int runs = 48, int steps = 30000, uint64_t state = 711) {
        if (n < 6 || k < 7 || k > 32 || best == 0) return;
        int v = 0;
        Word offset(k);
        for (int p = 0; p < k; p++) {
            offset[p] = v;
            v += d[p];
        }
        if (v > 160 || clauses.size() > 500) return;
        auto draw = [&]() {
            state ^= state >> 12;
            state ^= state << 25;
            state ^= state >> 27;
            return uint32_t((state * 2685821657736338717ULL) >> 32);
        };
        auto pick = [&](int h) { return int((uint64_t(draw()) * h) >> 32); };
        // A literal can be represented using either its support or its complement.
        // Only assignment changes inside the selected set need updates.
        vector<vector<pair<int, int>>> hits(v);
        for (int i = 0; i < int(clauses.size()); i++)
            for (auto [p, m] : clauses[i]) {
                bool flip = pop(m) * 2 > d[p];
                if (flip) m ^= all(d[p]);
                for (; m; m &= m - 1) hits[offset[p] + bit(m)].push_back({i, flip ? -1 : 1});
            }
        vector<Word> x(k, Word(n)), incumbent;
        Word pairs(v * v);
        vector<Word> sat(n, Word(clauses.size()));
        int local = INF, covered = 0, bad = 0;
        auto save = [&]() {
            if (!bad && ideal - covered < local) {
                incumbent = x;
                local = ideal - covered;
                if (local < best) accept(x);
            }
        };
        auto setCell = [&](int p, int r, int z) {
            int& cell = x[p][r];
            int a = offset[p] + cell, b = offset[p] + z;
            for (int q = 0; q < k; q++)
                if (p != q) {
                    int y = offset[q] + x[q][r];
                    covered -= (--pairs[a * v + y] == 0);
                    --pairs[y * v + a];
                    covered += (pairs[b * v + y]++ == 0);
                    ++pairs[y * v + b];
                }
            auto update = [&](int w, int delta) {
                for (auto [c, sign] : hits[w]) {
                    int& u = sat[r][c];
                    bad -= u == 0;
                    u += delta * sign;
                    bad += u == 0;
                }
            };
            update(a, -1);
            update(b, 1);
            cell = z;
        };
        for (int run = 0; run < runs && best; run++) {
            bool warm = !incumbent.empty() && (run % 4 == 1 || run % 4 == 2);
            if (warm)
                x = incumbent;
            else
                for (int r = 0; r < n; r++)
                    for (int p = 0; p < k; p++) x[p][r] = pick(d[p]);
            fill(pairs.begin(), pairs.end(), 0);
            covered = bad = 0;
            for (int r = 0; r < n; r++) {
                for (int p = 0; p < k; p++)
                    for (int q = 0; q < p; q++) {
                        int a = offset[p] + x[p][r], b = offset[q] + x[q][r];
                        covered += pairs[a * v + b]++ == 0;
                        ++pairs[b * v + a];
                    }
                for (int c = 0; c < int(clauses.size()); c++) {
                    int cnt = 0;
                    for (auto [p, m] : clauses[c]) cnt += (m & one(x[p][r])) != 0;
                    sat[r][c] = cnt;
                    bad += cnt == 0;
                }
            }
            save();
            double temp = warm ? .60 : 1.65, cool = std::pow(.065 / temp, 1. / steps);
            for (int t = 0; t < steps; t++, temp *= cool) {
                int r = pick(n), p = pick(k);
                if (d[p] < 2) continue;
                int a = x[p][r], s = pick(n), q = p, mode = pick(10);
                int u = pick(d[p] - 1);
                u += u >= a;
                int b = 0, w = 0;
                if (mode < 4) {
                    b = u = x[p][s];
                    w = a;
                    if (a == u) continue;
                } else if (mode == 4) {
                    s = r;
                    q = pick(k);
                    if (p == q || d[q] < 2) continue;
                    b = x[q][s];
                    w = pick(d[q] - 1);
                    w += w >= b;
                } else
                    s = -1;
                int prev = covered, err = bad;
                setCell(p, r, u);
                if (s >= 0) setCell(q, s, w);
                save();
                double gain = (covered - prev) - (1.1 + 5. * t / steps) * (bad - err);
                if (gain < 0 && (draw() + .5) / 4294967296. >= std::exp(gain / temp)) {
                    if (s >= 0) setCell(q, s, b);
                    setCell(p, r, a);
                }
            }
        }
    }

    // Each mask is computed on a single row, independently of all other rows.
    bool probeRow(Domains& a, int r) {
        if (!propagate(a)) return false;
        for (int p = 0; p < k; p++)
            if (pop(a[p][r]) > 1) {
                for (Mask v = a[p][r]; v; v &= v - 1) {
                    auto b = a;
                    b[p][r] = one(bit(v));
                    if (!propagate(b)) a[p][r] &= ~one(bit(v));
                }
                if (!a[p][r]) return false;
            }
        return propagate(a);
    }
    bool projectTwo() {
        if (best == INF || plain || k > 32 || n < 7 || n > 9) return false;
        auto base = initial();
        if (!probeRow(base, 0)) return true;
        for (auto& col : base) fill(col.begin(), col.end(), col[0]);
        struct Split {
            int p;
            vector<Mask> yes, no;
            tuple<int, int, int, int> rank;
        };
        vector<Split> options;
        for (int p = 0; p < k; p++)
            if (!incident[p].empty())
                for (Mask m = base[p][0]; m; m &= m - 1) {
                    auto y = base, z = base;
                    y[p][0] = one(bit(m));
                    z[p][0] ^= y[p][0];
                    if (!z[p][0] || !probeRow(y, 0) || !probeRow(z, 0)) continue;
                    Split s;
                    s.p = p;
                    int count = 0, ly = 0, lz = 0, eq = 0;
                    for (int j = 0; j < k; j++) {
                        s.yes.push_back(y[j][0]);
                        s.no.push_back(z[j][0]);
                        if (j == p) continue;
                        int a = pop(base[j][0]) - pop(y[j][0]), b = pop(base[j][0]) - pop(z[j][0]);
                        eq += a > 0 && b > 0 && pop(y[j][0]) == 1 && pop(z[j][0]) == 1;
                        count += a + b > 0;
                        ly += a;
                        lz += b;
                    }
                    if (!count) continue;
                    s.rank = {eq, count, min(ly, lz), ly + lz};
                    options.push_back(std::move(s));
                }
        if (options.empty()) return false;
        stable_sort(options.begin(), options.end(), [](auto& a, auto& b) { return a.rank > b.rank; });
        auto& S = options[0];
        vector<bool> used(k);
        used[S.p] = true;
        for (int i = 1; i < k; i++)
            for (auto& C : clauses) {
                bool incident = false;
                for (auto term : C)
                    if (used[term.first]) incident = true;
                if (incident)
                    for (auto term : C) used[term.first] = true;
            }
        auto it = find_if(options.begin(), options.end(), [&](auto& s) { return !used[s.p]; });
        if (it == options.end()) return false;
        if (trace)
            cerr << "indicators " << S.p << "=" << bit(S.yes[S.p]) << " and " << (it == options.end() ? -1 : it->p)
                 << "\n";
        vector<Word> x(k);
        auto close = [&](const Domains& a) {
            for (auto& v : a)
                if (find(v.begin(), v.end(), 0) != v.end()) return true;
            try {
                Relax b(*this, a, x);
                b.prepare();
                ++bounds;
                b.projected = true;
                if (!b.fast(true)) return false;
                if (b.cap >= best || b.realize()) {
                    ++cuts;
                    return true;
                }
                return false;
            } catch (Limit&) {
                return false;
            }
        };
        int budget = 500;
        auto refine = [&](auto&& self, const Domains& a, int depth) -> bool {
            if (--budget < 0) return false;
            if (close(a)) return true;
            if (depth == 0) return false;
            map<Word, Word> same;
            for (int r = 0; r < n; r++) {
                Word key;
                for (auto& c : a) key.push_back(c[r]);
                same[key].push_back(r);
            }
            int pivot = -1;
            Word rows;
            Domains ybest, zbest;
            tuple<int, int, int, int> score{-1, 0, 0, 0};
            for (auto& entry : same) {
                auto& rs = entry.second;
                int r = rs[0];
                for (int p = 0; p < k; p++)
                    if (!incident[p].empty() && pop(a[p][r]) > 1) {
                        for (Mask u = a[p][r]; u; u &= u - 1) {
                            Mask v = one(bit(u));
                            auto y = a, z = a;
                            y[p][r] = v;
                            z[p][r] ^= v;
                            bool oky = probeRow(y, r), okz = probeRow(z, r);
                            if (!oky && !okz) return true;
                            if (!oky || !okz) {
                                auto b = a;
                                for (int h : rs)
                                    for (int q = 0; q < k; q++) b[q][h] = (oky ? y : z)[q][r];
                                return self(self, b, depth - 1);
                            }
                            int num = 0, complement = 0, affected = 0;
                            for (int q = 0; q < k; q++)
                                if (q != p) {
                                    int sz = pop(a[q][r]), drop = sz - min(pop(y[q][r]), pop(z[q][r]));
                                    if (drop) {
                                        ++affected;
                                        num = max(num, 10000 * drop / sz);
                                        complement = max(complement, 10000 * (sz - pop(z[q][r])) / sz);
                                    }
                                }
                            auto key = make_tuple(num, -d[p], complement, int(rs.size()) * affected);
                            if (num && key > score) {
                                score = key;
                                pivot = p;
                                rows = rs;
                                ybest = std::move(y);
                                zbest = std::move(z);
                            }
                        }
                    }
            }
            if (pivot < 0) return false;
            int r = rows[0];
            if (trace && depth >= 6) cerr << "refine " << pivot << " at " << rows.size() << " rows\n";
            for (int j = 0; j <= int(rows.size()); j++) {
                auto b = a;
                for (int h = 0; h < int(rows.size()); h++)
                    for (int q = 0; q < k; q++) b[q][rows[h]] = (h < j ? ybest : zbest)[q][r];
                if (!self(self, b, depth - 1)) return false;
            }
            return true;
        };

        for (int t = 0; t <= n; t++) {
            auto a = base;
            for (int r = 0; r < n; r++)
                for (int j = 0; j < k; j++) a[j][r] = (r < t ? S.yes : S.no)[j];
            if (close(a)) continue;
            if (it == options.end()) return false;
            for (int i = 0; i <= t; i++)
                for (int j = 0; j <= n - t; j++) {
                    auto b = a;
                    for (int r = 0; r < n; r++) {
                        auto& w = (r < t ? r < i : r < t + j) ? it->yes : it->no;
                        for (int p = 0; p < k; p++) b[p][r] &= w[p];
                    }
                    if (!refine(refine, b, n >= 9 ? 8 : 0)) return false;
                }
        }
        return true;
    }

    // Enumerate joint counts of two binary predicates with a common implication.
    bool paired(const Domains& base) {
        if (n < 7 || n > 9 || k > 32 || plain) return false;
        vector<int> binary;
        for (int p = 0; p < k; p++)
            if (d[p] == 2) binary.push_back(p);
        if (binary.size() < 8) return false;
        int p = -1, q = -1, xp = 0, xq = 0;
        pair<int, int> high{0, 0};
        for (int j : binary)
            if (!incident[j].empty())
                for (int l : binary)
                    if (l < j && !incident[l].empty())
                        for (int r = 0; r < 4; r++) {
                            auto a = base, b = base;
                            a[l][0] &= one(r & 1);
                            b[j][0] &= one(r >> 1);
                            if (!propagate(a) || !propagate(b)) continue;
                            int both = 0, oneSide = 0;
                            for (int t = 0; t < k; t++)
                                if (d[t] > 2 && pop(base[t][0]) > 1) {
                                    both += pop(a[t][0]) == 1 && a[t][0] == b[t][0];
                                    oneSide += a[t][0] != base[t][0] || b[t][0] != base[t][0];
                                }
                            if (both && make_pair(both, oneSide) > high) {
                                p = l;
                                q = j;
                                xp = r & 1;
                                xq = r >> 1;
                                high = {both, oneSide};
                            }
                        }
        if (p < 0) return false;
        if (trace) cerr << "common implication " << p << " " << q << "\n";
        for (int t = 0; t <= n; t++)
            for (int i = 0; i <= t; i++)
                for (int j = 0; j <= n - t; j++) {
                    auto a = base;
                    vector<Word> x(k);
                    for (int r = 0; r < n; r++) {
                        int u = (r < t ? xp : 1 - xp), v = ((r < t ? r < i : r < t + j) ? xq : 1 - xq);
                        x[p].push_back(u);
                        x[q].push_back(v);
                        a[p][r] &= one(u);
                        a[q][r] &= one(v);
                    }
                    if (!propagate(a)) continue;
                    try {
                        Relax b(*this, a, x);
                        b.front = true;
                        b.prepare();
                        ++bounds;
                        if (!b.fast(true)) return false;
                        if (trace && b.visits >= 100000)
                            cerr << "joint counts " << t << " " << i << " " << j << " visits " << b.visits << " upper "
                                 << ideal - b.cap << " time " << since(t0) << "\n";
                        if (b.cap < best && !b.realize()) return false;
                        ++cuts;
                    } catch (Limit&) {
                        return false;
                    }
                }
        return true;
    }

    bool boundAtRoot(const Domains& a, vector<Word>& x) {
        if (plain) return false;
        if (!noSplit && (paired(a) || (n >= 8 && projectTwo()))) return true;
        if (!noPrices) {
            int nb = count_if(a.begin(), a.end(), [](const auto& v) { return pop(v[0]) == 2; });
            bool prices = n >= 7 && n <= 9 && nb <= 5 && count(d.begin(), d.end(), 3) >= 3;
            if ((prices && Relax(*this, a, x).priceRoot()) || Relax(*this, a, x).linkRoot()) {
                ++bounds;
                ++cuts;
                return true;
            }
        }
        return !noSplit && n < 8 && projectTwo();
    }
    void run() {
        Domains a = initial();
        if (propagate(a)) {
            seed(a);
            if (best != INF && n >= 7 && n <= 10 && count_if(d.begin(), d.end(), [](int x) { return x > 2; }) >= 2)
                anneal(n >= 9 ? 80 : 20);
            if (best != INF) {
                vector<Word> x(k);
                if (!boundAtRoot(a, x)) solve(0, a, x);
            }
        }
        if (best == INF)
            cout << "UNSAT\n";
        else {
            cout << "OPT " << ideal - best << "\n";
            for (int i = 0; i < n; i++) {
                for (int j = 0; j < k; j++) cout << (j ? " " : "") << suite[j][i];
                cout << "\n";
            }
        }
        cout << "END\n" << flush;
        cerr << "columns " << splitNodes << " packs " << packNodes << " lifts " << liftNodes << " relaxations "
             << bounds << " closed " << cuts << " seed_moves " << heur << " overload " << overloadCuts << " repeats "
             << repeatCuts << " triple " << triCuts << " joint " << jointCuts << " memo " << memo.size() << " shapes "
             << shapes.size() << " seconds " << since(t0) << "\n";
    }
};
static void job(string name, int n, Word flags) {
    Model m;
    m.noTri = flags[2];
    m.noRepeat = flags[3];
    m.noPrices = flags[4];
    m.noSplit = flags[5];
    m.plain = flags[0];
    m.trace = flags[1];
    m.load(name, n);
    m.run();
}
int main(int argc, char** argv) {
    try {
        {
            if (argc < 3)
                throw runtime_error(
                    "usage: column MODEL N [--plain] [--trace] [--no-triples] [--no-repeat] [--no-prices] "
                    "[--no-split]");
            Word flags(6);
            for (int i = 3; i < argc; i++) {
                if (string(argv[i]) == "--no-triples")
                    flags[2] = 1;
                else if (string(argv[i]) == "--no-repeat")
                    flags[3] = 1;
                else if (string(argv[i]) == "--no-prices")
                    flags[4] = 1;
                else if (string(argv[i]) == "--no-split")
                    flags[5] = 1;

                else if (string(argv[i]) == "--plain")
                    flags[0] = 1;
                else if (string(argv[i]) == "--trace")
                    flags[1] = 1;
                else
                    throw runtime_error("bad option");
            }
            size_t length;
            int n = stoi(argv[2], &length);
            need(argv[2][length] == '\0');
            job(argv[1], n, flags);
        }
        return 0;
    } catch (const exception& e) {
        cerr << e.what() << "\n";
        return 2;
    }
}
