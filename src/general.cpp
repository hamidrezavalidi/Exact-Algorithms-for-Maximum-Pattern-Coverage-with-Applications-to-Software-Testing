// Exact branch-and-bound solver for maximum pattern coverage.
//
// Every cell receives one symbol of its domain. A witness is a partial assignment. A pattern pays its reward once
// if at least one of its witnesses occurs. The solver maximizes the total reward or lists all assignments that
// reach a threshold.
//
// Bounds: prefix tree over the witnesses, prepayments, scope tables with look-ahead pricing, conflict bound between
// scopes, and block bound. Symmetric assignments are removed by lexicographic tests.
//
// Build: g++ -O3 -march=native -std=c++17 -pthread -fno-strict-aliasing general.cpp -o general   (needs AVX2)
// Usage: general INSTANCE [options]       The options and the input format are described in the README.

#include <condition_variable>
#include <algorithm>
#include <array>
#include <cmath>
#include <atomic>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <functional>
#include <iostream>
#include <map>
#include <mutex>
#include <numeric>
#include <random>
#include <string>
#include <thread>
#include <unordered_map>
#include <vector>
#include <immintrin.h>
using namespace std;
typedef uint32_t U;
typedef int64_t L;
typedef uint64_t N;
static double now() { return chrono::duration<double>(chrono::steady_clock::now().time_since_epoch()).count(); }
static L SC = 720;  // scale for fractional prepayments
struct Inst {
    int n;
    vector<int> dom;
    int G;
    vector<L> val;
    vector<vector<vector<pair<int, int>>>> wit;
};
static Inst load(const char* f) {
    Inst I;
    ifstream in(f);
    long W;
    in >> I.n >> I.G >> W;
    I.dom.resize(I.n);
    for (int& d : I.dom) in >> d;
    I.val.assign(I.G, 0);
    I.wit.resize(I.G);
    for (long i = 0; i < W; i++) {
        int g, k;
        L v;
        in >> g >> v >> k;
        if (!in || g < 0 || g >= I.G || v < 0 || k < 1 || k > I.n) {
            cerr << "bad witness: patterns need nonnegative rewards and nonempty witnesses\n";
            exit(1);
        }
        I.val[g] = v;
        vector<pair<int, int>> w(k);
        for (auto& p : w) in >> p.first >> p.second;
        I.wit[g].push_back(w);
    }
    if (!in) {
        cerr << "bad input\n";
        exit(1);
    }
    return I;
}
static const int MAXC = 256;  // maximum number of cells
// A set of cells.  Supports may span more cells than fit in one word, so they use a small bitset.
struct BS {
    static const int WN = (MAXC + 63) / 64;
    unsigned long long w[WN];
    BS() { memset(w, 0, sizeof w); }
    void set(int i) { w[i >> 6] |= 1ULL << (i & 63); }
    bool get(int i) const { return (w[i >> 6] >> (i & 63)) & 1; }
    bool subsetOf(const BS& o) const {
        for (int i = 0; i < WN; i++)
            if (w[i] & ~o.w[i]) return false;
        return true;
    }
    int count() const {
        int s = 0;
        for (int i = 0; i < WN; i++) s += __builtin_popcountll(w[i]);
        return s;
    }
    bool operator==(const BS& o) const { return !memcmp(w, o.w, sizeof w); }
    bool operator<(const BS& o) const {
        for (int i = WN; i-- > 0;)
            if (w[i] != o.w[i]) return w[i] < o.w[i];
        return false;
    }
};
struct BSHash {
    size_t operator()(const BS& b) const {
        size_t h = 1469598103934665603ULL;
        for (int i = 0; i < BS::WN; i++) {
            h ^= (size_t)b.w[i];
            h *= 1099511628211ULL;
        }
        return h;
    }
};
struct Item {
    U node, g;
};
struct Prob {
    Inst I;
    vector<int> ord, rk;
    struct Lit {
        int cl, sym, sg;
    };
    vector<int> csz;
    vector<vector<Lit>> clit;  // clauses on the cells, by rank
    void loadCons(const char* f) {
        ifstream z(f);
        int m;
        if (!(z >> m)) {
            cerr << "bad constraint file\n";
            exit(2);
        }
        csz.assign(m, 0);
        clit.assign(I.n, {});
        for (int c = 0; c < m; c++) {
            int k;
            z >> k;
            if (!z || k < 1) {
                cerr << "bad constraint file\n";
                exit(2);
            }
            csz[c] = k;
            for (int j = 0; j < k; j++) {
                int cell, sym, sg;
                z >> cell >> sym >> sg;
                if (!z || cell < 0 || cell >= I.n || sym < 0 || sym >= I.dom[cell] || sg < 0 || sg > 1) {
                    cerr << "bad constraint file\n";
                    exit(2);
                }
                clit[rk[cell]].push_back({c, sym, sg});
            }
        }
    }  // branching order and its inverse
    // suffix-closed trie, preorder numbered: node 0 is the empty witness
    vector<U> par, link, top;
    vector<int> cell, sym, dep;
    vector<Item> root;
    vector<vector<int>> perms;
    void build() {
        int n = I.n;
        rk.assign(n, 0);
        for (int r = 0; r < n; r++) rk[ord[r]] = r;
        struct T {
            map<pair<int, int>, int> ch;
        };
        vector<T> t(1);
        vector<vector<int>> raw;
        vector<pair<int, int>> own;  // (raw node, group)
        vector<int> rl(1, 0);
        function<int(const vector<pair<int, int>>&, size_t)> ins = [&](const vector<pair<int, int>>& w, size_t from) {
            int u = 0;
            for (size_t i = from; i < w.size(); i++) {
                auto it = t[u].ch.find(w[i]);
                if (it == t[u].ch.end()) {
                    int v = t.size();
                    t.push_back({});
                    t[u].ch[w[i]] = v;
                    u = v;
                } else
                    u = it->second;
            }
            return u;
        };
        vector<pair<vector<pair<int, int>>, int>> all;
        for (int g = 0; g < I.G; g++) {
            vector<vector<pair<int, int>>> S;
            for (auto w : I.wit[g]) {
                for (auto& p : w) p.first = rk[p.first];
                sort(w.begin(), w.end());
                bool ok = true;
                for (size_t i = 1; i < w.size(); i++)
                    if (w[i].first == w[i - 1].first) ok = false;
                if (ok) S.push_back(w);
            }
            sort(S.begin(), S.end(),
                 [](auto& a, auto& b) { return a.size() != b.size() ? a.size() < b.size() : a < b; });
            S.erase(unique(S.begin(), S.end()), S.end());
            vector<vector<pair<int, int>>> K;  // inclusion-minimal witnesses only
            for (auto& w : S) {
                bool dom = false;
                if (S.size() <= 3000)
                    for (auto& k : K)
                        if (k.size() < w.size() && includes(w.begin(), w.end(), k.begin(), k.end())) {
                            dom = true;
                            break;
                        }
                if (!dom) K.push_back(w);
            }
            for (auto& w : K) all.push_back({w, g});
        }
        for (auto& x : all)
            for (size_t p = 0; p <= x.first.size(); p++) ins(x.first, p);
        // preorder numbering, children by (rank, symbol)
        vector<int> pre(t.size());
        int c = 0;
        par.resize(t.size());
        cell.resize(t.size());
        sym.resize(t.size());
        dep.resize(t.size());
        link.resize(t.size());
        vector<array<int, 5>> st;
        st.push_back({0, 0, -1, 0, 0});
        vector<int> rawof(t.size());
        while (!st.empty()) {
            auto a = st.back();
            st.pop_back();
            int u = a[0];
            pre[u] = c;
            rawof[c] = u;
            par[c] = a[1];
            cell[c] = a[2];
            sym[c] = a[3];
            dep[c] = a[4];
            int me = c++;
            for (auto it = t[u].ch.rbegin(); it != t[u].ch.rend(); ++it)
                st.push_back({it->second, me, it->first.first, it->first.second, a[4] + 1});
        }
        // link: node with its first literal removed
        top.resize(c);
        for (int v = 1; v < c; v++) top[v] = dep[v] == 1 ? v : top[par[v]];
        link[0] = 0;
        for (int v = 1; v < c; v++) {
            if (dep[v] == 1) {
                link[v] = 0;
                continue;
            }
            U q = link[par[v]];
            link[v] = pre[t[rawof[q]].ch.at({cell[v], sym[v]})];
        }
        for (auto& x : all) root.push_back({(U)pre[ins(x.first, 0)], (U)x.second});
        sort(root.begin(), root.end(), [](Item a, Item b) { return a.node != b.node ? a.node < b.node : a.g < b.g; });
    }
};
static int useDAG = 1, benchStats = 0, compressLA = 2;
// Price many fixed residual lists on a shared max-sum circuit.
// Ids [0,G) are the current residual group weights. Sum gates preserve
// multiplicity. Max gates preserve symbol order and the cutoff at zero.
struct PriceCircuit {
    const Prob& p;
    int G;
    struct Gate {
        int start, size;
    };
    vector<Gate> gate;
    vector<int> args, active, weight, roots;
    vector<int> mult, choice;
    vector<L> value;
    struct Hash {
        size_t operator()(const vector<int>& x) const noexcept {
            size_t h = 1234567;
            for (int y : x) h = (h ^ (y + 97813)) * 1000003ULL;
            return h;
        }
    };
    unordered_map<vector<int>, int, Hash> intern;
    explicit PriceCircuit(const Prob& pb) : p(pb), G(p.I.G), weight(G, 0) {}
    int node(vector<int>& x, bool ismax) {
        if (!ismax && x.size() == 1) return x[0];
        if (!ismax && x.size() > 1) sort(x.begin(), x.end());
        int cnt = (int)x.size();
        x.push_back(ismax ? -2 : -1);
        int id = G + (int)gate.size();
        auto a = intern.emplace(x, id);
        if (!a.second) return a.first->second;
        gate.push_back({(int)args.size(), ismax ? -cnt : cnt});
        args.insert(args.end(), x.begin(), x.end() - 1);
        return id;
    }
    struct State {
        U u = 0;
        int cell = -1;
        vector<int> plus, alternatives;
    };
    void add(const vector<Item>& A) {
        vector<State> stack(1);
        vector<char> seen(G, 0);
        vector<U> path;
        auto flush = [&](State& s) {
            if (!s.alternatives.empty()) {
                s.plus.push_back(node(s.alternatives, true));
                s.alternatives.clear();
            }
        };
        auto close = [&]() {
            State& f = stack.back();
            flush(f);
            int id = node(f.plus, false);
            int c = p.cell[f.u];
            stack.pop_back();
            State& par = stack.back();
            if (c != par.cell) {
                flush(par);
                par.cell = c;
            }
            par.alternatives.push_back(id);
        };
        for (auto a : A) {
            if (!seen[a.g]) {
                seen[a.g] = 1;
                if (!weight[a.g]++) active.push_back(a.g);
            }
            U u = a.node;
            if (u != stack.back().u) {
                path.clear();
                while (stack.size() > size_t(1 + p.dep[u])) close();
                while (p.dep[u] + 1 > (int)stack.size()) {
                    path.push_back(u);
                    u = p.par[u];
                }
                while (u != stack.back().u) {
                    close();
                    path.push_back(u);
                    u = p.par[u];
                }
                while (!path.empty()) {
                    stack.emplace_back();
                    stack.back().u = path.back();
                    path.pop_back();
                }
            }
            stack.back().plus.push_back(a.g);
        }
        while (stack.size() > 1) close();
        flush(stack[0]);
        roots.push_back(node(stack[0].plus, false));
    }
    L evaluate(const vector<L>& R, const vector<L>& w, vector<int>& cnt, bool gradient = false) {
        size_t N = G + gate.size();
        value.resize(N);
        choice.resize(N);
        mult.assign(N, 0);
        L total = 0;
        for (int g : active) {
            value[g] = w[g];
            total += weight[g] * R[g];
        }
        int id = G;
        for (auto gate0 : gate) {
            int m = gate0.size;
            L v = 0;
            if (m < 0) {
                int best = -1;
                for (int k = gate0.start; k < gate0.start - m; k++) {
                    int j = args[k];
                    L x = value[j];
                    if (x > v) {
                        v = x;
                        best = j;
                    }
                }
                choice[id] = best;
            } else
                for (int k = gate0.start; k < gate0.start + m; k++) v += value[args[k]];
            value[id++] = v;
        }
        for (int j : roots) {
            total += value[j];
            ++mult[j];
        }
        while (id > G) {
            --id;
            int a = mult[id];
            if (!a) continue;
            auto op = gate[id - G];
            if (op.size < 0) {
                if (choice[id] >= 0) mult[choice[id]] += a;
            } else
                for (int k = op.start; k < op.start + op.size; k++) mult[args[k]] += a;
        }
        for (int g : active) cnt[g] = gradient ? weight[g] - mult[g] : mult[g];
        return total;
    }
};

struct Solver {
    // Clauses: a clause is violated once every one of its literals is falsified
    vector<int> ccnt;
    inline void cundo(int d, int a) {
        if (ccnt.empty()) return;
        for (const auto& L : P.clit[d])
            if (L.sg ? a != L.sym : a == L.sym) --ccnt[L.cl];
    }
    inline bool capply(int d, int a) {
        if (ccnt.empty()) return true;
        bool ok = true;
        for (const auto& L : P.clit[d])
            if (L.sg ? a != L.sym : a == L.sym)
                if (++ccnt[L.cl] == P.csz[L.cl]) ok = false;
        if (!ok) cundo(d, a);
        return ok;
    }
    const Prob& P;
    int n;
    vector<L> v, R, w;
    L theta;  // v,R,w scaled; w=v-R is what the tree pays per witness
    vector<vector<Item>> lst;
    vector<int> x;
    vector<char> sat;
    vector<U> stamp;
    U tick = 0;
    vector<vector<U>> newsat;
    N nodes = 0, leaves = 0;
    vector<N> cut;
    L best = -1;
    vector<int> bestx;
    bool stopfirst = false, found = false;
    N cap = 0;
    double tl = 0, t0 = 0;
    bool timeout = false;
    int pd = 0, pit = 0;
    N priced = 0;
    struct Fr {
        U node;
        int c;
        L sum, mx;
    };
    vector<Fr> st;
    vector<L> S;
    vector<L> selcnt;
    Solver(const Prob& p) : P(p), n(p.I.n) {
        if (!p.csz.empty()) ccnt.assign(p.csz.size(), 0);
        for (L a : P.I.val) v.push_back(a * SC);
        R.assign(v.size(), 0);
        w = v;
        lst.resize(n + 1);
        x.assign(n, -1);
        sat.assign(v.size(), 0);
        stamp.assign(v.size(), 0);
        newsat.resize(n + 1);
        cut.assign(n + 1, 0);
        cl.resize(n + 1);
        cs.resize(n + 1);
        theta = 0;
    }
    // bound of a sorted residual list: distinct prepayments + tree value; also fills S (first-cell table) if wanted
    L tree(const vector<Item>& A) {
        st.clear();
        st.push_back({0, -1, 0, 0});
        L pre = 0;
        ++tick;
        auto close = [&]() {
            Fr f = st.back();
            st.pop_back();
            L val = f.sum + f.mx;
            Fr& q = st.back();
            int c = P.cell[f.node];
            if (c != q.c) {
                q.sum += q.mx;
                q.mx = 0;
                q.c = c;
            }
            if (val > q.mx) q.mx = val;
        };
        for (const Item& a : A) {
            if (stamp[a.g] != tick) {
                stamp[a.g] = tick;
                pre += R[a.g];
            }
            U u = a.node;
            if (u != st.back().node) {
                int d = P.dep[u];
                U a2 = u;  // climb to the deepest open ancestor
                static thread_local vector<U> path;
                path.clear();
                while ((int)st.size() - 1 > d) close();
                while ((int)P.dep[a2] > (int)st.size() - 1) {
                    path.push_back(a2);
                    a2 = P.par[a2];
                }
                while (a2 != st.back().node) {
                    close();
                    path.push_back(a2);
                    a2 = P.par[a2];
                }
                for (size_t i = path.size(); i--;) st.push_back({path[i], -1, 0, 0});
            }
            st.back().sum += w[a.g];
        }
        while (st.size() > 1) close();
        return pre + st[0].sum + st[0].mx;
    }
    // subgradient of the tree value: how many witnesses of each group lie on the maximizing choices
    struct Q {
        int up, c;
        L sum, mx;
        int best, first, nextsel;
    };
    vector<Q> q;
    vector<int> path2, sel;
    vector<pair<int, U>> own;
    L treegrad(const vector<Item>& A, vector<int>& cn) {
        // node records are kept; each records its chosen children as a linked list, then a top-down sweep counts witnesses
        q.clear();
        own.clear();
        static thread_local vector<int> stk;
        static thread_local vector<U> nd;
        stk.assign(1, 0);
        nd.assign(1, 0);
        q.push_back({-1, -1, 0, 0, -1, -1, -1});
        L pre = 0;
        ++tick;
        auto fin = [&](int k) {
            Q& f = q[k];
            if (f.best >= 0) {
                q[f.best].nextsel = f.first;
                f.first = f.best;
            }
            f.sum += f.mx;
            f.mx = 0;
            f.best = -1;
        };
        auto close = [&]() {
            int k = stk.back();
            U u = nd[k];
            stk.pop_back();
            fin(k);
            L val = q[k].sum;
            int p = stk.back();
            Q& f = q[p];
            int c = P.cell[u];
            if (c != f.c) {
                fin(p);
                q[p].c = c;
            }
            if (val > q[p].mx) {
                q[p].mx = val;
                q[p].best = k;
            }
        };
        for (const Item& a : A) {
            if (stamp[a.g] != tick) {
                stamp[a.g] = tick;
                pre += R[a.g];
                cn[a.g] = 0;
            }
            U u = a.node;
            static thread_local vector<U> path;
            path.clear();
            if (u != nd[stk.back()]) {
                while ((int)stk.size() - 1 > P.dep[u]) close();
                U a2 = u;
                while (P.dep[a2] > (int)stk.size() - 1) {
                    path.push_back(a2);
                    a2 = P.par[a2];
                }
                while (a2 != nd[stk.back()]) {
                    close();
                    path.push_back(a2);
                    a2 = P.par[a2];
                }
                for (size_t i = path.size(); i--;) {
                    q.push_back({stk.back(), -1, 0, 0, -1, -1, -1});
                    nd.push_back(path[i]);
                    stk.push_back(q.size() - 1);
                }
            }
            q[stk.back()].sum += w[a.g];
            own.push_back({stk.back(), a.g});
        }
        while (stk.size() > 1) close();
        fin(0);
        sel.assign(q.size(), 0);
        sel[0] = 1;
        for (size_t k = 0; k < q.size(); k++)
            if (sel[k])
                for (int t = q[k].first; t >= 0; t = q[t].nextsel) sel[t] = 1;
        for (auto& o : own)
            if (sel[o.first]) ++cn[o.second];
        return pre + q[0].sum;
    }
    void setR(const vector<double>& r) {
        for (size_t g = 0; g < v.size(); g++) {
            L z = llround(r[g] * SC);
            z = max<L>(0, min(v[g], z));
            R[g] = z;
            w[g] = v[g] - z;
        }
    }
    vector<U> act;
    vector<float> pr, mo;
    vector<L> pb;
    vector<int> cnt;
    double s0 = 0.3, s1 = 0.003, n0 = 0.10, n1 = 0.02;
    // Minimize the bound over prepayments of the groups present: projected subgradient with momentum and geometric steps.
    // Any prepayment vector gives a valid bound, so rounding and early stopping are harmless.
    L price(const vector<Item>& A, int it, double = 0) {
        bool rootp = (A.size() == P.root.size());
        double a0 = rootp ? s0 : n0, a1 = rootp ? s1 : n1;
        if (cnt.empty()) {
            cnt.assign(v.size(), 0);
            pr.assign(v.size(), 0);
            mo.assign(v.size(), 0);
            pb.assign(v.size(), 0);
        }
        act.clear();
        ++tick;
        for (auto& i : A)
            if (stamp[i.g] != tick) {
                stamp[i.g] = tick;
                act.push_back(i.g);
            }
        for (U g : act) {
            pr[g] = float(R[g]) / SC;
            pb[g] = R[g];
            mo[g] = 0;
        }
        L bb = INT64_MAX;
        bool circuit = useDAG && it > 20;
        PriceCircuit net(P);
        if (circuit) net.add(A);
        for (int k = 0; k < it; k++) {
            L u = circuit ? net.evaluate(R, w, cnt) : treegrad(A, cnt);
            if (u < bb) {
                bb = u;
                for (U g : act) pb[g] = R[g];
                if (!rootp && prunebelow && bb < prunebelow) break;
            }
            float a = a0 * pow(a1 / a0, double(k) / it);
            for (U g : act) {
                float vg = float(v[g]) / SC;
                mo[g] = 0.7f * mo[g] + 0.3f * (1 - cnt[g]);
                pr[g] = min(vg, max(0.0f, pr[g] - a * vg * mo[g]));
                L z = lround(pr[g] * SC);
                z = max<L>(0, min(v[g], z));
                R[g] = z;
                w[g] = v[g] - z;
            }
        }
        L u = tree(A);
        if (u < bb) {
            bb = u;
            for (U g : act) pb[g] = R[g];
        }
        for (U g : act) {
            R[g] = pb[g];
            w[g] = v[g] - pb[g];
        }
        return bb;
    }
    L prunebelow = 0;
    // Knuth's estimator: random dives, weight = product of surviving children
    mt19937_64 rng{12345};
    vector<double> prof;
    double tsec = 0;
    double probe() {
        double W = 1, tot = 0, sec = 0;
        L got = 0;
        vector<vector<U>> und;
        int d = 0;
        vector<L> R0 = R, w0 = w;
        vector<vector<Item>> C(64);
        vector<Item> A = lst[0];
        for (; d < n;) {
            tot += W;
            prof[d] += W;
            double t0 = now();
            if (d && d <= pd && got + price(A, pit, 0.35) < theta) {
                sec += W * (now() - t0);
                break;
            }
            int K = P.I.dom[P.ord[d]];
            vector<pair<size_t, size_t>> blk;
            size_t rest = split(A, d, K, blk);
            vector<int> ok;
            L tr = treeR(A, rest, A.size(), false);
            U rt = tick;
            L pr = prepaid;
            for (int a = 0; a < K; a++) {
                x[d] = a;
                if (!symok(d)) continue;
                L q = got + tr + pr;
                size_t f = blk[a].first, e = blk[a].second;
                for (; f < e && P.link[A[f].node] == 0; f++) {
                    U g = A[f].g;
                    q += stamp[g] == rt ? w[g] : v[g];
                }
                if (f < e) q += block(A, f, e, rt);
                if (q < theta) continue;
                vector<U> ns;
                L g2 = got + build(A, blk[a], rest, C[a], ns);
                for (U g : ns) sat[g] = 0;
                ok.push_back(a);
                (void)g2;
            }
            vector<int> ok2;
            for (int a : ok) {
                L g2 = got;
                for (size_t f = blk[a].first; f < blk[a].second && P.link[A[f].node] == 0; f++) g2 += v[A[f].g];
                if (g2 + tree(C[a]) >= theta) ok2.push_back(a);
            }
            sec += W * (now() - t0);
            if (ok2.empty()) break;
            W *= ok2.size();
            int a = ok2[rng() % ok2.size()];
            x[d] = a;
            vector<U> ns;
            vector<Item> B;
            got += build(A, blk[a], rest, B, ns);
            und.push_back(ns);
            A.swap(B);
            ++d;
        }
        if (d == n) {
            tot += W;
            prof[n] += W;
            if (got > best) {
                best = got;
                bestx = x;
            }
        }
        for (auto& u : und)
            for (U g : u) sat[g] = 0;
        fill(x.begin(), x.end(), -1);
        R = R0;
        w = w0;
        tsec = sec;
        return tot;
    }
    size_t split(const vector<Item>& A, int d, int K, vector<pair<size_t, size_t>>& blk) {
        size_t e = 0;
        blk.assign(K, {0, 0});
        while (e < A.size() && A[e].node) {
            U u = P.top[A[e].node];
            if (P.cell[u] != d) break;
            int a = P.sym[u];
            size_t b = e;
            while (e < A.size() && A[e].node && P.top[A[e].node] == u) ++e;
            blk[a] = {b, e};
        }
        return e;
    }
    bool symok(int d) {  // lex-leader on the branching order
        for (const auto& p : P.perms) {
            bool dec = false;
            for (int r = 0; r <= d; r++) {
                int a = x[r], b = x[p[r]];
                if (b < 0) break;
                if (a < b) {
                    dec = true;
                    break;
                }
                if (a > b) return false;
            }
            (void)dec;
        }
        return true;
    }
    vector<vector<vector<Item>>> cl;
    vector<vector<vector<U>>> cs;
    L base = 0;
    // One pass over the witnesses avoiding cell d: their tree value and prepayments; stamps mark their groups.
    void dfs(int d, L got) { dfsA(d, got, lst[d]); }
    double rho = 0, tset = 0, tsea = 0;
    int droot = -1;
    bool over = false;
    N mask = 0x3fff;
    vector<int> rest_;  // adaptive splitting: stop when search time exceeds rho times setup time
    void dfsA(int d, L got, const vector<Item>& A) {
        if (timeout) return;
        ++nodes;
        if (tl > 0 && !(nodes & 1023) && now() - t0 > tl) {
            timeout = true;
            return;
        }
        if (d == n) {
            ++leaves;
            if (got > best) {
                best = got;
                bestx = x;
            }
            if (got >= theta) {
                found = true;
                if (list) {
                    lock_guard<mutex> k(*out);
                    printf("H %lld", (long long)(got / SC));
                    for (int i = 0; i < n; i++) printf(" %d", x[P.rk[i]]);
                    puts("");
                    fflush(stdout);
                } else if (stopfirst)
                    timeout = true;
                else
                    theta = got + SC;
            }
            return;
        }
        struct Keep {
            Solver& s;
            vector<pair<U, L>> o;
            ~Keep() {
                for (auto& p : o) {
                    s.R[p.first] = p.second;
                    s.w[p.first] = s.v[p.first] - p.second;
                }
            }
        } keep{*this, {}};
        if (d && d <= pd) {
            ++priced;
            if (!d0 || d > d0) {
                U t = ++tick;
                for (auto& i : A)
                    if (stamp[i.g] != t) {
                        stamp[i.g] = t;
                        keep.o.push_back({i.g, R[i.g]});
                    }
                prunebelow = theta - got;
                if (got + price(A, pit) < theta) {
                    ++cut[d];
                    return;
                }
            }
        }
        int K = P.I.dom[P.ord[d]];
        vector<pair<size_t, size_t>> blk;
        size_t rest = split(A, d, K, blk);
        if ((int)cl[d].size() < K) {
            cl[d].resize(K);
            cs[d].resize(K);
        }
        L tr = treeR(A, rest, A.size(), false);
        U rt = tick;  // tree value of the rest, stamps = rt
        L pr = prepaid;
        struct Ch {
            L ub;
            int a;
            L g2;
        };
        Ch ch[64];
        int nc = 0;
        for (int a = 0; a < K; a++) {
            x[d] = a;
            if (!symok(d)) {
                ++cut[d + 1];
                continue;
            }
            if (!capply(d, a)) {
                ++cut[d + 1];
                continue;
            }
            cundo(d, a);
            // quick test: rest and stripped block bounded separately
            L q = got + tr + pr;
            size_t b = blk[a].first, e = blk[a].second;
            size_t f = b;
            for (; f < e && P.link[A[f].node] == 0; f++) {
                U g = A[f].g;
                q += stamp[g] == rt ? w[g] : v[g];
            }  // each block starts with its full matches
            if (f < e) {
                q += block(A, f, e, rt);
            }
            if (q < theta) {
                ++cut[d + 1];
                continue;
            }
            vector<Item>& B = cl[d][a];
            auto& ns = cs[d][a];
            L g2 = got + build(A, blk[a], rest, B, ns);
            for (U g : ns) sat[g] = 0;
            ch[nc++] = {q, a, g2};
        }
        for (int k = 0; k < nc; k++) {
            x[d] = ch[k].a;
            L ub = ch[k].g2 + tree(cl[d][ch[k].a]);
            if (ub < theta) {
                ++cut[d + 1];
                ch[k] = ch[--nc];
                --k;
            } else
                ch[k].ub = ub;
        }
        sort(ch, ch + nc, [](const Ch& a, const Ch& b) { return a.ub > b.ub; });
        for (int k = 0; k < nc; k++) {
            if (timeout) break;
            if (ch[k].ub < theta) {
                ++cut[d + 1];
                continue;
            }
            if (d < (int)only.size() && ch[k].a != only[d]) continue;
            x[d] = ch[k].a;
            auto& ns = cs[d][ch[k].a];
            for (U g : ns) sat[g] = 1;
            capply(d, ch[k].a);
            if (collect && d + 1 == collect) {
                vector<int> p(x.begin(), x.begin() + d + 1);
                tasks.push_back(p);
            } else
                dfsA(d + 1, ch[k].g2, cl[d][ch[k].a]);
            cundo(d, ch[k].a);
            for (U g : ns) sat[g] = 0;
        }
        x[d] = -1;
    }
    int collect = 0, d0 = 0;
    vector<int> only;
    vector<vector<int>> tasks;
    bool list = false;
    mutex* out = nullptr;
    L prepaid = 0;
    // tree value over A[b,e); prepayments of distinct groups go to `prepaid`
    L treeR(const vector<Item>& A, size_t b, size_t e, bool strip) {
        st.clear();
        st.push_back({0, -1, 0, 0});
        prepaid = 0;
        ++tick;
        for (size_t i = b; i < e; i++) {
            U g = A[i].g;
            if (stamp[g] != tick) {
                stamp[g] = tick;
                prepaid += R[g];
            }
            put(A[i].node, w[g]);
        }
        while (st.size() > 1) closeTop();
        return st[0].sum + st[0].mx;
    }
    // stripped block a: tree value plus prepayments of groups not already paid with the rest
    vector<U> seen2;
    U tk2 = 0;
    L block(const vector<Item>& A, size_t f, size_t e, U rt) {
        if (seen2.empty()) seen2.assign(v.size(), 0);
        ++tk2;
        L p = 0;
        st.clear();
        st.push_back({0, -1, 0, 0});
        for (size_t i = f; i < e; i++) {
            U g = A[i].g;
            if (stamp[g] != rt && seen2[g] != tk2) {
                seen2[g] = tk2;
                p += R[g];
            }
            put(P.link[A[i].node], w[g]);
        }
        while (st.size() > 1) closeTop();
        return p + st[0].sum + st[0].mx;
    }
    inline void closeTop() {
        Fr f = st.back();
        st.pop_back();
        L val = f.sum + f.mx;
        Fr& q = st.back();
        int c = P.cell[f.node];
        if (c != q.c) {
            q.sum += q.mx;
            q.mx = 0;
            q.c = c;
        }
        if (val > q.mx) q.mx = val;
    }
    inline void put(U u, L pay) {
        if (u != st.back().node) {
            int d = P.dep[u];
            U a2 = u;
            U pa[64];
            int np = 0;
            while ((int)st.size() - 1 > d) closeTop();
            while (P.dep[a2] > (int)st.size() - 1) {
                pa[np++] = a2;
                a2 = P.par[a2];
            }
            while (a2 != st.back().node) {
                closeTop();
                pa[np++] = a2;
                a2 = P.par[a2];
            }
            while (np) st.push_back({pa[--np], -1, 0, 0});
        }
        st.back().sum += pay;
    }
    // rebuild the search state of a prefix, repricing exactly as the search does, then search below it
    void runTask(const vector<int>& t) {
        vector<L> R0 = R, w0 = w;
        L got = 0;
        vector<vector<U>> und;
        vector<Item> A = P.root, B;
        bool ok = true;
        fill(x.begin(), x.end(), -1);
        for (size_t d = 0; d < t.size(); d++) {
            if (d && (int)d <= pd) {
                prunebelow = 0;
                price(A, pit);
            }
            vector<pair<size_t, size_t>> blk;
            size_t rest = split(A, d, P.I.dom[P.ord[d]], blk);
            vector<U> ns;
            got += build(A, blk[t[d]], rest, B, ns);
            und.push_back(ns);
            x[d] = t[d];
            capply(d, t[d]);
            A.swap(B);
        }
        if (ok) dfsA(t.size(), got, A);
        for (auto& u : und)
            for (U g : u) sat[g] = 0;
        for (size_t d = t.size(); d-- > 0;) cundo(d, t[d]);
        fill(x.begin(), x.end(), -1);
        R = R0;
        w = w0;
    }
    // child list: strip the matched literal, merge with the witnesses that avoid this cell, drop paid groups and duplicates
    L build(const vector<Item>& A, pair<size_t, size_t> bk, size_t rest, vector<Item>& B, vector<U>& ns) {
        B.clear();
        ns.clear();
        L add = 0;
        size_t i = bk.first;
        while (i < bk.second && P.link[A[i].node] == 0) {
            U g = A[i].g;
            if (!sat[g]) {
                sat[g] = 1;
                ns.push_back(g);
                add += v[g];
            }
            ++i;
        }
        size_t j = rest;
        auto push = [&](Item t) {
            if (sat[t.g]) return;
            if (!B.empty() && B.back().node == t.node && B.back().g == t.g) return;
            B.push_back(t);
        };
        while (i < bk.second && j < A.size()) {
            Item s{P.link[A[i].node], A[i].g};
            if (s.node < A[j].node || (s.node == A[j].node && s.g <= A[j].g)) {
                push(s);
                ++i;
            } else
                push(A[j++]);
        }
        while (i < bk.second) {
            push({P.link[A[i].node], A[i].g});
            ++i;
        }
        while (j < A.size()) push(A[j++]);
        return add;
    }
};

// ---- scope tables -------------------------------------------------------------------------------------------------
// The residual witnesses live on a few maximal supports ("scopes"). Because cells are fixed in one global order, the
// content of a scope is always a prefix of its cells, so every value the bound needs from a scope is a table entry.
typedef __m256i V;
static inline unsigned hmax(V x) {
    __m128i m = _mm_max_epu16(_mm256_castsi256_si128(x), _mm256_extracti128_si256(x, 1));
    return 65535u - (unsigned)_mm_extract_epi16(_mm_minpos_epu16(_mm_xor_si128(m, _mm_set1_epi16(-1))), 0);
}
static int backward = 1, pairMode = 3;
static atomic<N> pairCalls{0}, pairEdges{0}, pairCuts{0};
static inline unsigned hminp(V x) { return 65535u - hmax(_mm256_xor_si256(x, _mm256_set1_epi16(-1))); }
struct PairData {
    struct Matrix {
        V row[16], tr[16];
    };
    struct Arc {
        int j, u, v, k;
    };
    vector<U> map, idx;
    vector<Matrix> mat;
    vector<vector<Arc>> arcs;
    V valid[MAXC];
    bool wide = false;
};

struct Tab {
    PairData extra;
    struct Scope {
        int m;
        int c[64];
    };
    struct State {
        U child, h, l, ln, mk;
    };  // first child state, first H vector, list of newly paid groups, alive mask
    vector<Scope> sc;
    vector<State> stt;
    vector<V> H;
    vector<U> lists;
    vector<N> masks;
    int mw = 0;
    vector<U> rg;
    vector<int> rid;
    L sumR = 0;
    vector<vector<pair<int, int>>> at;  // cell -> (scope, position)
    vector<U> rootst;
    bool ok = true;
    vector<vector<unsigned>> mxh;
};

struct Fast : Solver {
    N hitCalls = 0, hitEdges = 0, hitCuts = 0;
    ~Fast() {
        pairCalls += hitCalls;
        pairEdges += hitEdges;
        pairCuts += hitCuts;
    }

    Fast(const Prob& p) : Solver(p) {
        sat2.assign(v.size(), 0);
        local.resize(n + 2);
    }
    vector<char> sat2;
    vector<vector<Item>> local;
    vector<int> lev;
    N tabs = 0;
    double ttab = 0;
    int maxst = 40000000;
    // tables for the residual list A at depth d0; returns false if a table would be too large
    bool make(Tab& t, const vector<Item>& A, int d0) {
        ++tabs;
        t.sc.clear();
        t.stt.clear();
        t.H.clear();
        t.lists.clear();
        t.masks.clear();
        t.rg.clear();
        t.at.assign(n, {});
        t.rootst.clear();
        t.mxh.clear();
        t.sumR = 0;
        // supports of the residual witnesses
        static thread_local unordered_map<BS, int, BSHash> id;
        id.clear();
        vector<BS> sup;
        vector<int> of(A.size());
        BS pm;
        int pi = -1;
        U pn = ~0u;
        for (size_t i = 0; i < A.size(); i++) {
            if (A[i].node != pn) {
                pn = A[i].node;
                BS m;
                for (U u = pn; u; u = P.par[u]) m.set(P.cell[u]);
                if (!(m == pm) || pi < 0) {
                    auto it = id.find(m);
                    if (it == id.end()) {
                        it = id.insert({m, (int)sup.size()}).first;
                        sup.push_back(m);
                    }
                    pi = it->second;
                    pm = m;
                }
            }
            of[i] = pi;
        }
        vector<int> o(sup.size());
        iota(o.begin(), o.end(), 0);
        sort(o.begin(), o.end(), [&](int a, int b) {
            int x = sup[a].count(), y = sup[b].count();
            return x != y ? x > y : sup[a] < sup[b];
        });
        vector<int> asg(sup.size());
        vector<BS> mx;
        for (int k : o) {
            int f = -1;
            for (size_t j = 0; j < mx.size(); j++)
                if (sup[k].subsetOf(mx[j])) {
                    f = j;
                    break;
                }
            if (f < 0) {
                f = mx.size();
                mx.push_back(sup[k]);
            }
            asg[k] = f;
        }
        vector<vector<Item>> part(mx.size());
        for (size_t i = 0; i < A.size(); i++) part[asg[of[i]]].push_back(A[i]);
        ++tick;
        for (auto& i : A)
            if (stamp[i.g] != tick) {
                stamp[i.g] = tick;
                t.sumR += R[i.g];
                if (R[i.g] > 0) {
                    rid2[i.g] = t.rg.size();
                    t.rg.push_back(i.g);
                } else
                    rid2[i.g] = -1;
            }
        t.mw = (t.rg.size() + 63) / 64;
        if (t.mw > 256) t.mw = 0;  // refunds are skipped above this size
        for (size_t j = 0; j < mx.size(); j++) {
            Tab::Scope q;
            q.m = 0;
            double st = 1, pr = 1;
            for (int c = 0; c < n; c++)
                if (mx[j].get(c)) {
                    q.c[q.m] = c;
                    t.at[c].push_back({(int)j, q.m});
                    q.m++;
                    pr *= P.I.dom[P.ord[c]];
                    st += pr;
                }
            if (st + t.stt.size() > maxst) return false;
            t.sc.push_back(q);
            t.rootst.push_back(t.stt.size());
            t.stt.push_back({0, 0, 0, 0, 0});
            t.mxh.push_back(vector<unsigned>(q.m, 0));
            cur = j;
            fill(t, q, t.rootst.back(), 0, part[j]);
        }
        if (pairMode && t.ok) preparePair(t, d0);
        // 16-bit safety: no cell total can exceed 65535 in any state
        for (int c = 0; c < n; c++) {
            N z = 0;
            for (auto& p : t.at[c]) z += t.mxh[p.first][p.second];
            if (z > 65535) t.ok = false;
            if (z > 32767) t.extra.wide = true;
        }
        return true;
    }
    size_t cur = 0;
    vector<int> rid2;
    void fill(Tab& t, const Tab::Scope& q, U id, int pos, const vector<Item>& A) {
        // H vectors for the unresolved cells pos..m-1: value of the subtree below (cell, symbol)
        U h = t.H.size();
        t.stt[id].h = h;
        t.H.resize(h + (q.m - pos), _mm256_setzero_si256());
        st.clear();
        st.push_back({0, -1, 0, 0});
        auto top1 = [&]() {
            Fr f = st.back();
            L val = f.sum + f.mx;
            int c = P.cell[f.node], k = 0;
            while (q.c[pos + k] != c) ++k;
            if (val > 65535) {
                t.ok = false;
                val = 65535;
            }
            t.mxh[cur][pos + k] = max<unsigned>(t.mxh[cur][pos + k], val);
            ((uint16_t*)&t.H[h + k])[P.sym[f.node]] = val;
        };
        auto pop = [&]() {
            if (st.size() == 2) top1();
            closeTop();
        };
        for (const Item& a : A) {
            U u = a.node;
            if (u != st.back().node) {
                int d = P.dep[u];
                U a2 = u;
                U pa[64];
                int np = 0;
                while ((int)st.size() - 1 > d) pop();
                while (P.dep[a2] > (int)st.size() - 1) {
                    pa[np++] = a2;
                    a2 = P.par[a2];
                }
                while (a2 != st.back().node) {
                    pop();
                    pa[np++] = a2;
                    a2 = P.par[a2];
                }
                while (np) st.push_back({pa[--np], -1, 0, 0});
            }
            st.back().sum += w[a.g];
        }
        while (st.size() > 1) pop();
        t.stt[id].mk = t.masks.size();
        t.masks.resize(t.masks.size() + t.mw, 0);
        if (t.mw)
            for (const Item& a : A)
                if (rid2[a.g] >= 0) t.masks[t.stt[id].mk + rid2[a.g] / 64] |= N(1) << (rid2[a.g] % 64);
        if (pos == q.m) return;
        int d = q.c[pos], K = P.I.dom[P.ord[d]];
        vector<pair<size_t, size_t>> blk;
        size_t rest = split(A, d, K, blk);
        U c0 = t.stt.size();
        t.stt[id].child = c0;
        t.stt.resize(c0 + K, {0, 0, 0, 0, 0});
        if ((int)local.size() < n + 2) local.resize(n + 2);
        vector<Item> B;
        for (int a = 0; a < K; a++) {
            B.clear();
            U l0 = t.lists.size();
            size_t i = blk[a].first, e = blk[a].second;
            for (; i < e && P.link[A[i].node] == 0; i++) {
                U g = A[i].g;
                if (!sat2[g]) {
                    sat2[g] = 1;
                    t.lists.push_back(g);
                }
            }
            U l1 = t.lists.size();
            size_t j = rest;
            auto push = [&](Item z) {
                if (sat2[z.g]) return;
                if (!B.empty() && B.back().node == z.node && B.back().g == z.g) return;
                B.push_back(z);
            };
            while (i < e && j < A.size()) {
                Item z{P.link[A[i].node], A[i].g};
                if (z.node < A[j].node || (z.node == A[j].node && z.g <= A[j].g)) {
                    push(z);
                    ++i;
                } else
                    push(A[j++]);
            }
            while (i < e) {
                push({P.link[A[i].node], A[i].g});
                ++i;
            }
            while (j < A.size()) push(A[j++]);
            t.stt[c0 + a].l = l0;
            t.stt[c0 + a].ln = l1 - l0;
            fill(t, q, c0 + a, pos + 1, B);
            for (U k = l0; k < l1; k++) sat2[t.lists[k]] = 0;
        }
    }
    // static search below depth d0 with the tables
    struct Lv {
        V S[MAXC];
        L sum;
        vector<U> s;
    };
    vector<Lv> lv;
    vector<int> paid;
    vector<char> psat;
    int alph(int d) const { return P.I.dom[P.ord[d]]; }
    void preparePair(Tab& t, int start) {
        auto& e = t.extra;
        e.map.resize(t.stt.size(), 0);
        e.mat.emplace_back();
        e.arcs.resize(n + 1);
        for (int d = start; d < n; d++) {
            alignas(32) uint16_t y[16];
            for (int a = 0; a < 16; a++) y[a] = a < alph(d) ? 0 : 65535;
            e.valid[d] = _mm256_load_si256((const V*)y);
            for (int j = 0; j < (int)t.sc.size(); j++) {
                auto& q = t.sc[j];
                int k = 0;
                while (k < q.m && q.c[k] < d) ++k;
                for (int l = k + 1; l < q.m; l++) {
                    int from = q.c[k], to = q.c[l];
                    if (backward) swap(from, to);
                    e.arcs[d].push_back({j, from, to, l - k - 1});
                }
            }
            sort(e.arcs[d].begin(), e.arcs[d].end(), [](auto a, auto b) {
                if (a.u != b.u) return backward ? a.u > b.u : a.u < b.u;
                return backward ? a.v > b.v : a.v < b.v;
            });
        }
        for (int j = 0; j < (int)t.sc.size(); j++) project(t, t.sc[j], t.rootst[j], 0);
    }
    // The child upper envelopes are already tightened. Eliminate their
    // differences against the original vector for each remaining variable.
    void project(Tab& t, const Tab::Scope& q, U id, int pos) {
        int m = q.m - pos;
        if (m < 2 || !t.ok) return;
        auto& e = t.extra;
        auto& z = t.stt[id];
        int ka = alph(q.c[pos]);
        if (m > 2)
            for (int a = 0; a < ka; a++) project(t, q, z.child + a, pos + 1);
        if (!t.ok) return;
        auto* hp = (uint16_t*)(t.H.data() + z.h);
        int high[64][16] = {}, h[64][16] = {};
        for (int a = 0; a < ka; a++) {
            auto& ch = t.stt[z.child + a];
            auto* hc = (uint16_t*)(t.H.data() + ch.h);
            L pay = 0;
            for (U l = 0; l < ch.ln; l++) pay += w[t.lists[ch.l + l]];
            for (int l = 1; l < m; l++) {
                int best = -65535;
                for (int b = 0; b < alph(q.c[pos + l]); b++)
                    best = max(best, int(hc[(l - 1) * 16 + b]) - hp[l * 16 + b]);
                high[l][a] = best;
                pay += best;
            }
            if (pay > hp[a]) {
                cerr << "invalid envelope\n";
                exit(4);
            }
            h[0][a] = int(pay);
        }
        e.map[id] = (U)e.idx.size();
        for (int l = 1; l < m; l++) {
            int kb = alph(q.c[pos + l]);
            alignas(32) uint16_t M[16][16] = {}, B[16][16] = {};
            int nz = 0;
            for (int b = 0; b < kb; b++) {
                int top = -1000000;
                for (int a = 0; a < ka; a++) {
                    auto* hc = (uint16_t*)(t.H.data() + t.stt[z.child + a].h);
                    top = max(top, int(hc[(l - 1) * 16 + b]) - high[l][a]);
                }
                h[l][b] = top;
                for (int a = 0; a < ka; a++) {
                    auto* hc = (uint16_t*)(t.H.data() + t.stt[z.child + a].h);
                    int gap = top + high[l][a] - hc[(l - 1) * 16 + b];
                    M[a][b] = B[b][a] = (uint16_t)min(65535, gap);
                    nz |= M[a][b];
                }
            }
            e.idx.push_back(nz ? (U)e.mat.size() : 0);
            if (nz) {
                e.mat.emplace_back();
                memcpy(e.mat.back().row, backward ? B : M, sizeof M);
                memcpy(e.mat.back().tr, backward ? M : B, sizeof M);
            }
        }
        // Normalize signed coordinates using zero-sum offsets.
        int adjust = 0;
        for (int l = 0; l < m; l++) {
            int kb = alph(q.c[pos + l]);
            int low = *min_element(h[l], h[l] + kb);
            for (int b = 0; b < kb; b++) h[l][b] -= low;
            adjust += low;
        }
        if (adjust < 0) {
            cerr << "negative normalization\n";
            exit(4);
        }
        for (int l = 0; l < m; l++) {
            int kb = alph(q.c[pos + l]);
            for (int b = 0; b < kb; b++) {
                int val = h[l][b] + (l == 0 ? adjust : 0);
                if (val > 65535) {
                    t.ok = false;
                    return;
                }
                hp[16 * l + b] = (uint16_t)val;
            }
            auto num = &q - t.sc.data();
            t.mxh[num][pos + l] = max<unsigned>(t.mxh[num][pos + l], hmax(t.H[z.h + l]));
        }
    }
    // Saturated min-plus convolution. With the cost of each source symbol,
    // send the largest valid vector and recover the unused source costs.
    inline void sendMsg(const PairData& e, U index, int i, int j, V* g) const {
        auto& m = e.mat[index];
        const uint16_t* gi = (const uint16_t*)(g + i);
        V out = _mm256_set1_epi16(-1);
        int ka = alph(i), kb = alph(j);
        for (int a = 0; a < ka; a++)
            out = _mm256_min_epu16(out, _mm256_adds_epu16(m.row[a], _mm256_set1_epi16((short)gi[a])));
        {
            V debit = _mm256_setzero_si256();
            const uint16_t* mo = (const uint16_t*)&out;
            for (int b = 0; b < kb; b++)
                debit = _mm256_max_epu16(debit, _mm256_subs_epu16(_mm256_set1_epi16((short)mo[b]), m.tr[b]));
            g[i] = _mm256_or_si256(e.valid[i], _mm256_sub_epi16(g[i], debit));
        }
        g[j] = _mm256_adds_epu16(g[j], out);
    }
    // Dualize all pair losses that do not belong to a scope through d.
    // The returned unary prices are valid for ALL choices of d.
    L prices(const Tab& t, const Lv& st, int d, V* shift, const char* touched) {
        const auto& e = t.extra;
        V g[MAXC];
        unsigned peak[MAXC];
        ++hitCalls;
        for (int i = d + 1; i < n; i++) {
            V z = st.S[i];
            peak[i] = hmax(z);
            g[i] = _mm256_or_si256(e.valid[i], _mm256_sub_epi16(_mm256_set1_epi16((short)peak[i]), z));
        }

        for (auto arc : e.arcs[d]) {
            int i = arc.u, j = arc.v;
            if (i == d || j == d) continue;
            U h = e.idx[e.map[st.s[arc.j]] + arc.k];
            if (!h) continue;

            ++hitEdges;
            sendMsg(e, h, i, j, g);
        }
        L delta = 0;
        for (int j = d + 1; j < n; j++) {
            if (touched[j]) {
                shift[j] = _mm256_subs_epu16(_mm256_set1_epi16(32767), _mm256_adds_epu16(st.S[j], g[j]));
                delta += L(peak[j]) - 32767;
            } else
                delta -= hminp(g[j]);
        }
        return delta;
    }

    int lvl = 0;
    void sfs(Tab& t, int d, L cur, int stage) {  // cur = paid rewards + prepayments (minus refunds already taken)
        if (timeout) return;
        ++nodes;
        if (!(nodes & mask) && droot >= 0 && d > droot && now() - tsea > rho * tset) {
            timeout = over = true;
            return;
        }
        if (tl > 0 && !probing && !(nodes & 0xffff) && now() - t0 > tl) {
            timeout = true;
            return;
        }
        double tin = 0;
        if (probing) {
            en += PW;
            tin = now();
        }
        if (d == n) {
            leafAt(cur, t);
            return;
        }
        if (stage < (int)lev.size() && d == lev[stage]) {
            relevel(d, stage + 1);
            return;
        }
        Lv& a = lv[d];
        const auto& A = t.at[d];
        int K = P.I.dom[P.ord[d]];
        V T[MAXC];
        // cells touched by the scopes through d
        int tc[MAXC], nt = 0;
        static thread_local int mark[MAXC];
        for (auto& p : A) {
            const auto& q = t.sc[p.first];
            for (int k = p.second + 1; k < q.m; k++)
                if (!mark[q.c[k]]) {
                    mark[q.c[k]] = 1;
                    tc[nt++] = q.c[k];
                }
        }
        L base = a.sum - hmax(a.S[d]);
        for (int k = 0; k < nt; k++) {
            mark[tc[k]] = 0;
            base -= hmax(a.S[tc[k]]);
            T[tc[k]] = a.S[tc[k]];
        }
        for (auto& p : A) {
            const auto& q = t.sc[p.first];
            const V* h = &t.H[t.stt[a.s[p.first]].h] + 1;
            for (int k = p.second + 1; k < q.m; k++, h++) T[q.c[k]] = _mm256_sub_epi16(T[q.c[k]], *h);
        }
        V shift[MAXC];
        L diff = 0;
        bool dual = pairMode == 3 && !t.extra.wide;
        char touched[MAXC];
        if (dual) {
            memset(touched, 0, n);
            for (int k = 0; k < nt; k++) touched[tc[k]] = 1;
            diff = prices(t, a, d, shift, touched);
        }
        struct Ch {
            L ub, cur;
            int a;
            L dual;
        };
        Ch ch[16];
        int nc = 0;
        for (int x0 = 0; x0 < K; x0++) {
            x[d] = x0;
            if (!symok(d)) {
                ++cut[d + 1];
                continue;
            }
            if (!capply(d, x0)) {
                ++cut[d + 1];
                continue;
            }
            cundo(d, x0);
            V Z[MAXC];
            for (int k = 0; k < nt; k++) Z[tc[k]] = T[tc[k]];
            L c2 = cur;
            size_t p0 = paid.size();
            for (auto& p : A) {
                const auto& q = t.sc[p.first];
                const Tab::State& z = t.stt[t.stt[a.s[p.first]].child + x0];
                const V* h = t.H.data() + z.h;
                for (int k = p.second + 1; k < q.m; k++, h++) Z[q.c[k]] = _mm256_add_epi16(Z[q.c[k]], *h);
                for (U k = 0; k < z.ln; k++) {
                    U g = t.lists[z.l + k];
                    if (!psat[g]) {
                        psat[g] = 1;
                        paid.push_back(g);
                        c2 += w[g];
                    }
                }
            }
            while (paid.size() > p0) {
                psat[paid.back()] = 0;
                paid.pop_back();
            }
            L u = base + c2;
            L up = u + diff;
            if (dual) {
                for (int k = 0; k < nt; k++) {
                    int j = tc[k];
                    u += hmax(Z[j]);
                    up += hmax(_mm256_add_epi16(Z[j], shift[j]));
                }
                if (up < u && up < theta) {
                    ++hitCuts;
                    ++cut[d + 1];
                    continue;
                }
            } else
                for (int k = 0; k < nt; k++) u += hmax(Z[tc[k]]);
            if (u < theta) {
                ++cut[d + 1];
                continue;
            }
            ch[nc++] = {u, c2, x0, dual ? min(u, up) : u};
        }
        if (nc > 1) sort(ch, ch + nc, [](const Ch& p, const Ch& q) { return p.ub > q.ub; });
        int i0 = 0, i1 = nc;
        double mul = 1;
        if (probing) {
            et += PW * (now() - tin);
            if (!nc) return;
            i0 = rp() % nc;
            i1 = i0 + 1;
            mul = nc;
        }
        for (int i = i0; i < i1; i++) {
            double tb = probing ? now() : 0;
            if (ch[i].ub < theta) {
                ++cut[d + 1];
                continue;
            }
            int x0 = ch[i].a;
            Lv& b = lv[d + 1];
            x[d] = x0;
            capply(d, x0);
            b.s = a.s;
            size_t p0 = paid.size();
            for (int c = d + 1; c < n; c++) b.S[c] = a.S[c];
            for (int k = 0; k < nt; k++) b.S[tc[k]] = T[tc[k]];
            for (auto& p : A) {
                const auto& q = t.sc[p.first];
                U nsid = t.stt[a.s[p.first]].child + x0;
                const Tab::State& z = t.stt[nsid];
                b.s[p.first] = nsid;
                const V* h = t.H.data() + z.h;
                for (int k = p.second + 1; k < q.m; k++, h++) b.S[q.c[k]] = _mm256_add_epi16(b.S[q.c[k]], *h);
                for (U k = 0; k < z.ln; k++) {
                    U g = t.lists[z.l + k];
                    if (!psat[g]) {
                        psat[g] = 1;
                        paid.push_back(g);
                    }
                }
            }
            b.sum = ch[i].ub - ch[i].cur;
            const L refundCache = refund(t, b);
            bool go = ch[i].dual - refundCache >= theta;
            if (probing) {
                et += PW * mul * (now() - tb);
                PW *= mul;
            }
            if (!go)
                ++cut[d + 1];
            else
                sfs(t, d + 1, ch[i].cur, stage);
            cundo(d, x0);
            while (paid.size() > p0) {
                psat[paid.back()] = 0;
                paid.pop_back();
            }
            if (timeout) {
                if (over && d == droot)
                    for (int j = i; j < nc; j++)
                        if (ch[j].ub >= theta) rest_.push_back(ch[j].a);
                break;
            }
        }
        x[d] = -1;
    }
    // prepayments of groups that are neither paid nor still reachable
    L refund(Tab& t, Lv& b) {
        if (!t.mw) return 0;
        N m[256];
        int W = t.mw;
        if (W > 256) return 0;
        memset(m, 0, W * 8);
        for (U z : b.s) {
            const N* q = t.masks.data() + t.stt[z].mk;
            for (int k = 0; k < W; k++) m[k] |= q[k];
        }
        L r = 0;
        for (int k = 0; k < W; k++) {
            N y = ~m[k];
            if (k == W - 1 && t.rg.size() % 64) y &= (N(1) << (t.rg.size() % 64)) - 1;
            while (y) {
                int i = __builtin_ctzll(y);
                y &= y - 1;
                U g = t.rg[k * 64 + i];
                if (!psat[g]) r += R[g];
            }
        }
        return r;
    }
    void leafAt(L cur, Tab& t) {
        L got = basegot;
        for (int g : paid) got += v[g];
        (void)cur;
        (void)t;
        ++leaves;
        if (got > best) {
            best = got;
            bestx = x;
        }
        if (got >= theta) {
            if (list) {
                lock_guard<mutex> k(*out);
                printf("H %lld", (long long)(got / SC));
                for (int i = 0; i < n; i++) printf(" %d", x[P.rk[i]]);
                puts("");
                fflush(stdout);
            } else
                theta = got + SC;
        }
    }
    L basegot = 0;
    // reprice at the current prefix, rebuild the tables for it and continue
    void start(const vector<Item>& A, int d, L got,
               int stage) {  // rewards `got` are already paid; their groups are absent from A
        vector<int> op;
        op.swap(paid);
        L ob = basegot;
        basegot = got;
        vector<Lv> ol;
        ol.swap(lv);
        lv.resize(n + 1);
        double ts = now();
        vector<pair<U, L>> o;
        U z = ++tick;
        for (auto& i : A)
            if (stamp[i.g] != z) {
                stamp[i.g] = z;
                o.push_back({i.g, R[i.g]});
            }
        prunebelow = theta - got;
        L u = got + price(A, pit);
        if (u >= theta && lans && stage < (int)la.size() && la[stage] > 0) {
            lookahead(A, d, got, la[stage], lans, lait);
        }
        if (u >= theta) {
            double q = now();
            Tab* t = new Tab;
            if (rid2.empty()) rid2.assign(v.size(), -1);
            if (!make(*t, A, d) || !t->ok) {
                cerr << "table limit: use a smaller -q scale\n";
                exit(3);
            }
            ttab += now() - q;
            Lv& a = lv[d];
            a.s = t->rootst;
            for (int c = 0; c < n; c++) a.S[c] = _mm256_setzero_si256();
            a.sum = 0;
            for (size_t j = 0; j < t->sc.size(); j++) {
                const V* h = &t->H[t->stt[t->rootst[j]].h];
                for (int k = 0; k < t->sc[j].m; k++) a.S[t->sc[j].c[k]] = _mm256_add_epi16(a.S[t->sc[j].c[k]], h[k]);
            }
            for (int c = d; c < n; c++) a.sum += hmax(a.S[c]);
            if (probing) et += PW * (now() - ts);
            const vector<Item>* sv = curA;
            int sd = curd;
            curA = &A;
            curd = d;
            --nodes;
            if (droot == d) {
                tsea = now();
                tset = tsea - ts;
            }
            sfs(*t, d, got + t->sumR, stage);
            curA = sv;
            curd = sd;
            delete t;
        } else
            ++cut[d];
        for (auto& p : o) {
            R[p.first] = p.second;
            w[p.first] = v[p.first] - p.second;
        }
        lv.swap(ol);
        basegot = ob;
        op.swap(paid);
    }
    const vector<Item>* curA = nullptr;
    int curd = 0;
    bool probing = false;
    double PW = 1, et = 0, en = 0;
    mt19937_64 rp{777};
    mt19937_64 rg2{99};

    // Rebuild the actual sample, since the weights will change. The global
    // sat array still includes all groups paid along the sampled path.
    void restoreSample(const vector<Item>& A, vector<Item>& dest, int end) {
        dest.clear();
        for (auto it : A)
            if (!sat[it.g]) {
                U u = it.node;
                while (u && P.cell[P.top[u]] < end) {
                    U f = P.top[u];
                    if (P.sym[f] != x[P.cell[f]]) {
                        u = 0;
                        break;
                    }
                    u = P.link[u];
                }
                if (u) dest.push_back({u, it.g});
            }
        sort(dest.begin(), dest.end(), [](auto a, auto b) { return a.node != b.node ? a.node < b.node : a.g < b.g; });
        dest.erase(unique(dest.begin(), dest.end(), [](auto a, auto b) { return a.node == b.node && a.g == b.g; }),
                   dest.end());
    }

    // During lookahead, permanent groups cannot be satisfied by a sampled
    // prefix. Their untouched witness lists start at or beyond the depth.
    // Save suffix totals and per-child slacks for an exact sparse overlay.
    struct Overlay {
        vector<vector<Item>> batch;
        vector<Item> start;
        vector<L> slack, base;
        vector<int> reach, first;
    };
    void cache(Overlay& h, const vector<Item>& A, int end) {
        h.batch.resize(n);
        h.reach.assign(v.size(), -1);
        h.base.assign(n + 1, 0);
        int m = (int)P.par.size();
        h.first.assign(m, -1);
        h.slack.resize(m);
        vector<U> last(m), arm(m);
        vector<L> val(m), mx(m);
        vector<char> removable(v.size());
        for (auto i : A)
            if (P.cell[i.node] < end) removable[i.g] = 1;
        for (int k = 0; k < (int)A.size(); k++) {
            auto i = A[k];
            int c = P.cell[P.top[i.node]];
            if (removable[i.g]) {
                h.start.push_back(i);
                continue;
            }
            if (h.first[i.node] < 0) h.first[i.node] = k;
            val[i.node] += w[i.g];
            h.reach[i.g] = max(h.reach[i.g], c);
            if (c < end) h.batch[c].push_back(i);
        }
        for (int u = 1; u < m; u++) {
            U& prev = last[P.par[u]];
            arm[u] = (prev && P.cell[prev] == P.cell[u]) ? arm[prev] : u;
            prev = u;
        }
        for (int u = m - 1; u > 0; u--) {
            U j = arm[u];
            mx[j] = max(mx[j], val[u]);
            if (u == int(j)) {
                val[P.par[u]] += mx[j];
                if (!P.par[u]) h.base[P.cell[u]] += mx[j];
            }
        }
        for (int u = 1; u < m; u++) h.slack[u] = mx[arm[u]] - val[u];
        for (U g = 0; g < v.size(); g++)
            if (h.reach[g] >= 0) h.base[h.reach[g]] += R[g];
        for (int j = n - 1; j >= 0; --j) h.base[j] += h.base[j + 1];
    }
    void bring(vector<Item>& A, const vector<Item>& fresh, vector<Item>& temp) {
        temp.clear();
        auto cmp = [](const Item& a, const Item& b) { return a.node != b.node ? a.node < b.node : a.g < b.g; };
        merge(A.begin(), A.end(), fresh.begin(), fresh.end(), back_inserter(temp), cmp);
        temp.erase(unique(temp.begin(), temp.end(), [](auto a, auto b) { return a.node == b.node && a.g == b.g; }),
                   temp.end());
        A.swap(temp);
    }
    L overlay(const vector<Item>& A, const Overlay& h, int depth, const vector<Item>& fixed) {
        st.clear();
        st.push_back({0, -1, 0, 0});
        L pre = h.base[depth];
        ++tick;
        auto close = [&]() {
            Fr f = st.back();
            st.pop_back();
            L val = f.sum + f.mx - h.slack[f.node];
            Fr& q = st.back();
            int c = P.cell[f.node];
            if (c != q.c) {
                q.sum += q.mx;
                q.mx = 0;
                q.c = c;
            }
            if (val > q.mx) q.mx = val;
        };
        for (auto a : A) {
            U u = a.node;
            int k = h.first[u];
            bool dup = false;
            if (k >= 0 && h.reach[a.g] >= depth)
                for (; k < (int)fixed.size() && fixed[k].node == u; k++)
                    if (fixed[k].g == a.g) {
                        dup = true;
                        break;
                    }
            if (dup) continue;
            if (h.reach[a.g] < depth && stamp[a.g] != tick) {
                stamp[a.g] = tick;
                pre += R[a.g];
            }
            if (u != st.back().node) {
                U stack[64];
                int z = 0;
                while ((int)st.size() > P.dep[u] + 1) close();
                while ((int)st.size() < P.dep[u] + 1) {
                    stack[z++] = u;
                    u = P.par[u];
                }
                while (u != st.back().node) {
                    close();
                    stack[z++] = u;
                    u = P.par[u];
                }
                while (z) st.push_back({stack[--z], -1, 0, 0});
            }
            st.back().sum += w[a.g];
        }
        while (st.size() > 1) close();
        return pre + st[0].sum + st[0].mx;
    }

    void lookahead(const vector<Item>& A0, int d, L got0, int ahead, int ns, int it) {
        double _pt = now();
        vector<vector<Item>> Q;
        vector<L> G;
        int K0 = min(n, d + ahead);
        bool sparse = compressLA >= 2;
        Overlay h;
        const auto& sampleA = A0;
        if (sparse) cache(h, sampleA, K0);
        for (int tr = 0; tr < ns * 6 && (int)Q.size() < ns; tr++) {
            vector<Item> A = sparse ? h.start : sampleA, B;
            L got = got0;
            vector<vector<U>> und;
            int e = d;
            bool live = true;
            for (; e < K0; e++) {
                if (sparse) bring(A, h.batch[e], B);
                int K = P.I.dom[P.ord[e]];
                vector<pair<size_t, size_t>> blk;
                size_t rest = split(A, e, K, blk);
                vector<int> ok;
                vector<vector<Item>> C(K);
                for (int a = 0; a < K; a++) {
                    x[e] = a;
                    if (!symok(e)) continue;
                    if (!capply(e, a)) continue;
                    cundo(e, a);
                    if (sparse && h.base[e + 1] + got >= theta) {
                        ok.push_back(a);
                        continue;
                    }
                    vector<U> ns2;
                    L g2 = got + build(A, blk[a], rest, C[a], ns2);
                    for (U g : ns2) sat[g] = 0;
                    if (g2 + (sparse ? overlay(C[a], h, e + 1, sampleA) : tree(C[a])) >= theta) ok.push_back(a);
                }
                if (ok.empty()) {
                    live = false;
                    break;
                }
                int a = ok[rg2() % ok.size()];
                x[e] = a;
                capply(e, a);
                vector<U> ns2;
                got += build(A, blk[a], rest, B, ns2);
                und.push_back(ns2);
                A.swap(B);
            }
            for (int c = e; c-- > d;) cundo(c, x[c]);
            if (live && sparse) restoreSample(A0, A, K0);
            for (auto& u : und)
                for (U g : u) sat[g] = 0;
            for (int c = d; c < n; c++) x[c] = -1;
            if (live) {
                Q.push_back(A);
                G.push_back(got);
            }
        }
        if (Q.size() < 2) return;
        double _sample = now() - _pt;
        PriceCircuit net(P);
        if (useDAG)
            for (auto& a : Q) net.add(a);
        double _built = now() - _pt - _sample;
        int M = v.size();
        vector<float> r(M), m(M, 0);
        vector<int> gr(M), c1(M);
        for (int g = 0; g < M; g++) r[g] = float(R[g]) / SC;
        vector<L> bR = R;
        double bb = 1e300;
        for (int k = 0; k < it; k++) {
            std::fill(gr.begin(), gr.end(), 0);
            double u = 0;
            if (useDAG)
                u = double(net.evaluate(R, w, gr, true));
            else
                for (auto& A : Q) {
                    u += treegrad(A, c1);
                    ++tick;
                    for (auto& i : A)
                        if (stamp[i.g] != tick) {
                            stamp[i.g] = tick;
                            gr[i.g] += 1 - c1[i.g];
                        }
                }
            if (u < bb) {
                bb = u;
                bR = R;
            }
            float a = 0.3 * pow(0.02, double(k) / it);
            for (int g = 0; g < M; g++) {
                float vg = float(v[g]) / SC;
                m[g] = 0.7f * m[g] + 0.3f * gr[g] / Q.size();
                r[g] = min(vg, max(0.0f, r[g] - a * vg * m[g]));
                L z = lround(r[g] * SC);
                R[g] = max<L>(0, min(v[g], z));
                w[g] = v[g] - R[g];
            }
        }
        if (benchStats)
            fprintf(stderr, "lookahead sample %.4f compile %.4f optimize %.4f gates %zu\n", _sample, _built,
                    now() - _pt - _sample - _built, net.gate.size());
        R = bR;
        for (int g = 0; g < M; g++) w[g] = v[g] - R[g];
    }
    vector<int> la;
    int lans = 0, lait = 0;
    void relevel(int d, int stage) {  // materialize the residual list of the current prefix
        vector<Item> A = *curA, B;
        L got = basegot;
        vector<vector<U>> und;
        for (int e = curd; e < d; e++) {
            vector<pair<size_t, size_t>> blk;
            size_t rest = split(A, e, P.I.dom[P.ord[e]], blk);
            vector<U> ns;
            got += build(A, blk[x[e]], rest, B, ns);
            und.push_back(ns);
            A.swap(B);
        }
        vector<int> pp = paid;
        for (int g : pp) psat[g] = 0;
        start(A, d, got, stage);
        for (int g : pp) psat[g] = 1;
        for (auto& u : und)
            for (U g : u) sat[g] = 0;
    }
    void runFast(const vector<int>& t) {
        if (psat.empty()) psat.assign(v.size(), 0);
        vector<L> R0 = R, w0 = w;
        L got = 0;
        vector<vector<U>> und;
        vector<Item> A = P.root, B;
        std::fill(x.begin(), x.end(), -1);
        for (size_t d = 0; d < t.size(); d++) {
            vector<pair<size_t, size_t>> blk;
            size_t rest = split(A, d, P.I.dom[P.ord[d]], blk);
            vector<U> ns;
            got += build(A, blk[t[d]], rest, B, ns);
            und.push_back(ns);
            x[d] = t[d];
            capply(d, t[d]);
            A.swap(B);
        }
        int s0 = 0;
        while (s0 < (int)lev.size() && lev[s0] <= (int)t.size()) ++s0;
        start(A, t.size(), got, s0);
        for (auto& u : und)
            for (U g : u) sat[g] = 0;
        for (size_t d = t.size(); d-- > 0;) cundo(d, t[d]);
        std::fill(x.begin(), x.end(), -1);
        R = R0;
        w = w0;
    }
};
struct Args {
    string inst, ord = "-", sym = "-", done, cons;
    L th = 1;
    int it = 1500, pd = 0, pit = 12, depth = 0, thr = 1, probes = 0, part = 0, parts = 1;
    double tl = 0, n0 = 0.1, n1 = 0.02;
    bool list = false, fast = false;
    vector<int> lev;
    int tprobe = 0, eprobe = 0;
    vector<int> only;
    vector<int> la;
    int lans = 30, lait = 150;
    double rho = 0, grow = 4;
    unsigned long long mask = 0x3fff;
};

// Compiled max-sum bounds. All indices below are ranks in the supplied order.
// This path is optional. The table search handles every graph, state space,
// or request that is not supported here.
#include <sstream>
#include <set>
#include <limits>
namespace blocks {
using Byte = unsigned char;
using Vec = __m128i;
static N calls = 0;
static int mode = -1;
static inline int hi(Vec a) {
    a = _mm_max_epu8(a, _mm_srli_si128(a, 8));
    a = _mm_max_epu8(a, _mm_srli_si128(a, 4));
    a = _mm_max_epu8(a, _mm_srli_si128(a, 2));
    a = _mm_max_epu8(a, _mm_srli_si128(a, 1));
    return _mm_cvtsi128_si32(a) & 255;
}
static int countBits(N s) { return int(__builtin_popcountll(s)); }
static int firstBit(N s) { return int(__builtin_ctzll(s)); }
static vector<int> bits(N s) {
    vector<int> x;
    for (; s; s &= s - 1) x.push_back(firstBit(s));
    return x;
}
struct Matrix {
    alignas(16) Byte v[16][16]{}, tr[16][16]{};
    int top = 0;
    void set(int i, int j, int a) {
        v[i][j] = tr[j][i] = Byte(a);
        top = max(top, a);
    }
};
struct Tuple {
    int first = 0, last = 0;
};
struct Factor {
    N scope = 0;
    int u = -1, v = -1;      // interfaces left in the binary relaxation
    vector<int> key, inner;  // fixed key and the eliminated private coordinates
    vector<Tuple> tuples;
    vector<int> hits;
    vector<Matrix> mat;
    Matrix env;
    int peak = 0;
    bool projected() const { return !inner.empty(); }
};
struct Barrier {};
static void require(bool ok) {
    if (!ok) throw Barrier();
}
struct Index {
    int dom[64]{};
    int id(const vector<int>& cells, const int* x) const {
        int t = 0;
        for (int c : cells) t = t * dom[c] + x[c];
        return t;
    }
    int size(const vector<int>& cells, int limit = 2000000) const {
        int n = 1;
        for (int c : cells) {
            require(n <= limit / dom[c]);
            n *= dom[c];
        }
        return n;
    }
    int pairs(const Factor& f) const { return dom[f.u] * dom[f.v]; }
};
struct Term {
    int slot;
    bool matrix, rev;
    int a, b;
};
struct Step {
    int x, k, p[3] = {-1, -1, -1}, d = 0, sz[3] = {1, 1, 1};
    vector<Term> terms;
    int kernel = 0;
    Term in[3]{};
    vector<int> finish;  // original factors completed at this step
};
struct Plan {
    vector<Step> steps;
    vector<int> inputs;
    int maxArity = 0;
    // Assign summands to the last occurring variable. Each output message
    // goes to exactly one earlier bucket. Several disconnected roots are OK.
    void compile(const Index& I, const vector<Factor>& F, const vector<int>& order, const vector<int>& fs) {
        inputs = fs;
        int rank[64];
        fill(rank, rank + 64, -1);
        for (int x : order) {
            rank[x] = (int)steps.size();
            Step s{};
            s.x = x;
            s.k = I.dom[x];
            steps.push_back(s);
        }
        for (int i : fs) {
            auto& f = F[i];
            int u = f.u, v = f.v;
            require(rank[u] >= 0 && rank[v] >= 0);
            bool rev = rank[u] > rank[v];
            if (rev) swap(u, v);
            auto& s = steps[rank[v]];
            s.terms.push_back({i, true, rev, u, -1});
            s.finish.push_back(i);
        }
        for (int i = int(order.size()) - 1; i >= 0; --i) {
            auto& s = steps[i];
            vector<int> pp;
            for (auto t : s.terms)
                for (int a : {t.a, t.b})
                    if (a >= 0) pp.push_back(a);
            sort(pp.begin(), pp.end(), [&](int a, int b) { return rank[a] < rank[b]; });
            pp.erase(unique(pp.begin(), pp.end()), pp.end());
            require(pp.size() <= 3);
            s.d = (int)pp.size();
            for (int j = 0; j < s.d; j++) {
                s.p[j] = pp[j];
                s.sz[j] = I.dom[pp[j]];
            }
            maxArity = max(s.d, maxArity);
            if (s.d >= 2) {
                int mask = 0;
                bool ok = true;
                for (Term t : s.terms) {
                    int k = -1;
                    if (t.a >= 0 && t.b < 0)
                        for (int j = 0; j < s.d; j++)
                            if (s.p[j] == t.a) k = j;
                    if (s.d == 2 && t.a == s.p[0] && t.b == s.p[1]) k = 2;
                    if (k < 0 || (mask & (1 << k)))
                        ok = false;
                    else {
                        mask |= 1 << k;
                        s.in[k] = t;
                    }
                }
                if (ok && s.d == 3 && mask == 7 && s.in[2].matrix) s.kernel = 3;
                if (ok && s.d == 2 && (mask & 3) == 3) s.kernel = mask == 7 ? 2 : 1;
            }
            if (s.d)
                steps[rank[pp.back()]].terms.push_back({i, false, false, s.d > 1 ? s.p[0] : -1, s.d > 2 ? s.p[1] : -1});
        }
    }
};
struct alignas(16) Store {
    Byte z[16][16][16];
};
struct Work {
    const Plan* plan = nullptr;
    vector<Store> msg;
    int best[64]{};
    const Matrix* mat[128]{};
    void init(const Plan& p) {
        plan = &p;
        msg.resize(p.steps.size());
    }
    inline Vec eval(const Step& s, const int* x) const {
        Vec sum = _mm_setzero_si128();
        for (const Term& t : s.terms) {
            int a = t.a < 0 ? 0 : x[t.a];
            const Byte* q =
                t.matrix ? (t.rev ? mat[t.slot]->tr[a] : mat[t.slot]->v[a])
                         : (t.b < 0 ? (t.a < 0 ? msg[t.slot].z[0][0] : msg[t.slot].z[0][a]) : msg[t.slot].z[a][x[t.b]]);
            sum = _mm_add_epi8(sum, _mm_load_si128((const Vec*)q));
        }
        return sum;
    }
    inline const Byte* src(const Term& t) const {
        return t.matrix ? (t.rev ? mat[t.slot]->tr[0] : mat[t.slot]->v[0]) : msg[t.slot].z[0][0];
    }
    // Max over the common cell of three binary tables. Broadcast that
    // cell's partial score and vectorize over the last surviving index.
    void star(const Step& s, Store& dst) const {
        const Vec *a = (const Vec*)src(s.in[0]), *b = (const Vec*)src(s.in[1]);
        auto& t = s.in[2];
        const Vec* c = (const Vec*)(t.rev ? mat[t.slot]->v[0] : mat[t.slot]->tr[0]);
        for (int i = 0; i < s.sz[0]; i++) {
            for (int j = 0; j < s.sz[1]; j++) {
                alignas(16) Byte x[16];
                _mm_store_si128((Vec*)x, _mm_add_epi8(a[i], b[j]));
                Vec m = _mm_setzero_si128();
                for (int k = 0; k < s.k; k++) m = _mm_max_epu8(m, _mm_add_epi8(_mm_set1_epi8(char(x[k])), c[k]));
                _mm_store_si128((Vec*)dst.z[i][j], m);
            }
        }
    }
    template <bool extra>
    void chain(const Step& s, Store& dst) const {
        const Vec *a = (const Vec*)src(s.in[0]), *b = (const Vec*)src(s.in[1]);
        const Store* c = extra ? &msg[s.in[2].slot] : nullptr;
        for (int i = 0; i < s.sz[0]; i++) {
            for (int j = 0; j < s.sz[1]; j++) {
                Vec z = _mm_add_epi8(a[i], b[j]);
                if (extra) z = _mm_add_epi8(z, _mm_load_si128((const Vec*)c->z[i][j]));
                dst.z[0][i][j] = Byte(hi(z));
            }
        }
    }
    int solve(const Matrix* const* in, Matrix* res = nullptr) {
        for (int j : plan->inputs) mat[j] = in[j];
        int out = 0, y[64];
        for (int i = int(plan->steps.size()) - 1; i >= (res ? 2 : 0); i--) {
            const auto& s = plan->steps[i];
            if (s.kernel == 3) {
                star(s, msg[i]);
                continue;
            }
            if (s.kernel == 1) {
                chain<false>(s, msg[i]);
                continue;
            }
            if (s.kernel == 2) {
                chain<true>(s, msg[i]);
                continue;
            }
            if (s.d == 0) {
                best[i] = hi(eval(s, y));
                out += best[i];
                continue;
            }
            Byte* dest = &msg[i].z[0][0][0];
            const int l = s.d == 3 ? s.sz[0] : 1;
            const int m = s.d >= 2 ? s.sz[s.d - 2] : 1;
            const int n = s.sz[s.d - 1];
            for (int a = 0; a < l; ++a) {
                if (s.d == 3) y[s.p[0]] = a;
                for (int b = 0; b < m; ++b) {
                    if (s.d >= 2) y[s.p[s.d - 2]] = b;
                    Byte* data = dest + 256 * a + 16 * b;
                    for (int c = 0; c < n; ++c) {
                        y[s.p[s.d - 1]] = c;
                        data[c] = Byte(hi(eval(s, y)));
                    }
                }
            }
        }
        if (res) {
            const auto& u = plan->steps[0];
            const auto& v = plan->steps[1];
            Vec total = _mm_setzero_si128();
            alignas(16) Byte costs[16];
            _mm_store_si128((Vec*)costs, eval(u, y));
            for (int a = 0; a < u.k; ++a) {
                y[u.x] = a;
                Vec t = _mm_add_epi8(eval(v, y), _mm_set1_epi8(char(out + costs[a])));
                total = _mm_max_epu8(total, t);
                _mm_store_si128((Vec*)res->v[a], t);
            }
            res->top = hi(total);
            return res->top;
        }
        return out;
    }
    inline int opt(int i, const int* x) const {
        auto& s = plan->steps[i];
        const Store& m = msg[i];
        switch (s.d) {
            case 0:
                return best[i];
            case 1:
                return m.z[0][0][x[s.p[0]]];
            case 2:
                return m.z[0][x[s.p[0]]][x[s.p[1]]];
            default:
                return m.z[x[s.p[0]]][x[s.p[1]]][x[s.p[2]]];
        }
    }
};

// Each unpaid witness goes to one maximal containing scope.
struct Model : Index {
    const Prob& P;
    int n, cut = 0, level = -1;
    L unit = 0, pre = 0;
    vector<int> prices;
    vector<double> freq;
    vector<Factor> F;
    vector<int> outer, core, switches, freeOrder, hubOrder, stops, coreKeys;
    N hub = 0;
    Plan Lplan, Hplan;
    vector<Plan> marginal;
    vector<Matrix> deck;
    vector<int> carrier;
    vector<N> masks;
    explicit Model(const Prob& p) : P(p), n(p.I.n) {
        require(n >= 2 && n < 63);
        for (int i = 0; i < n; i++) {
            dom[i] = p.I.dom[p.ord[i]];
            require(dom[i] > 0 && dom[i] <= 16);
        }
    }
    void scan() {
        int G = P.I.G;
        freq.assign(G, 0);
        prices.resize(G);
        for (L v : P.I.val) {
            require(v >= 0);
            unit = std::gcd(unit, v);
        }
        require(unit > 0);
        masks.resize(P.root.size());
        set<N> scopes;
        for (int j = 0; j < (int)P.root.size(); j++) {
            auto a = P.root[j];
            N mask = 0;
            double p = 1;
            for (U u = a.node; u; u = P.par[u]) {
                int i = P.cell[u];
                mask |= N(1) << i;
                p /= dom[i];
            }
            masks[j] = mask;
            freq[a.g] += p;
        }
        for (int g = 0; g < G; g++) {
            L r = P.I.val[g] / unit;
            require(r < 1000000);
            if (freq[g] >= 0.5)
                pre += r;
            else
                prices[g] = int(r);
        }
        require(pre < 1000000000);
        for (int j = 0; j < (int)masks.size(); j++)
            if (prices[P.root[j].g]) {
                scopes.insert(masks[j]);
                require(scopes.size() <= 512);
            }
        require(!scopes.empty());
        L total = 0;
        for (N m : scopes) {
            bool dominated = false;
            for (N z : scopes)
                if (m != z && !(m & ~z)) {
                    dominated = true;
                    break;
                }
            if (!dominated) {
                total += size(bits(m), 200000);
                require(total <= 3000000);
                F.emplace_back();
                F.back().scope = m;
            }
        }
        require(!F.empty() && F.size() <= 100);
        sort(F.begin(), F.end(),
             [](const Factor& a, const Factor& b) { return countBits(a.scope) > countBits(b.scope); });
        carrier.assign(masks.size(), -1);
        L inserts = 0;
        map<N, int> owner;
        for (int j = 0; j < (int)masks.size(); j++)
            if (prices[P.root[j].g]) {
                N s = masks[j];
                if (!owner.count(s)) {
                    int best = INT32_MAX, id = -1;
                    for (int i = 0; i < (int)F.size(); ++i)
                        if (!(s & ~F[i].scope)) {
                            int cost = size(bits(F[i].scope ^ s));
                            if (cost < best) {
                                id = i;
                                best = cost;
                            }
                        }
                    require(id >= 0);
                    owner[s] = id;
                }
                int id = carrier[j] = owner[s];
                inserts += size(bits(F[id].scope ^ s));
                require(inserts <= 30000000);
            }
    }
    // Keep pair scopes. On larger scopes expose the two shared variables
    // and maximize over the other coordinates until they are assigned.
    bool partition(int r) {
        N fix = (N(1) << r) - 1, rest = ((N(1) << n) - 1) ^ fix;
        if (countBits(rest) < 2) return false;
        N big = 0, shared = 0;
        for (auto& f : F)
            if (countBits(f.scope & rest) > 2) {
                N z = f.scope & rest;
                if (z != f.scope) return false;
                shared |= big & z;
                big |= z;
            }
        if (big && (!shared || big != rest)) return false;
        if (mode < 0 && !big && sizeLimit(rest) > 5000000) return false;
        if (mode < 0 && big && countBits(rest & ~shared) < 4) return false;
        hub = shared;
        cut = r;
        outer.clear();
        core.clear();
        switches.clear();
        freeOrder.clear();
        hubOrder.clear();
        stops.clear();
        for (int j = 0; j < (int)F.size(); j++) {
            Factor& f = F[j];
            N z = f.scope & rest;
            f.inner.clear();
            if (countBits(z) > 2) {
                if (countBits(z & shared) != 2) return false;
                f.inner = bits(z & ~shared);
                if (f.inner.size() > 4) return false;
                z &= shared;
                switches.push_back(j);
            } else if (big && ((z & shared) != 0 && (z & ~shared) != 0))
                return false;
            if (countBits(z) < 2) {
                N more = (z & shared) ? shared : (rest & ~shared);
                if (countBits(more) < 2) return false;
                while (countBits(z) < 2) z |= (more & ~z) & -(more & ~z);
            }
            auto a = bits(z);
            f.u = a[0];
            f.v = a[1];
            f.key = bits(f.scope & fix);
            if ((z & shared) != 0)
                core.push_back(j);
            else
                outer.push_back(j);
        }
        if (!big) {
            freeOrder = bits(rest);
        } else {
            vector<int> todo = switches;
            switches.clear();
            while (!todo.empty()) {
                int best = -1, bi = 0;
                for (int j : todo) {
                    int score = 0;
                    if (!switches.empty()) {
                        N prev = F[switches.back()].scope & ~hub, cur = F[j].scope & ~hub;
                        for (int l : outer)
                            if ((F[l].scope & prev) && (F[l].scope & cur)) score++;
                    }
                    if (score > best) {
                        bi = j;
                        best = score;
                    }
                }
                todo.erase(find(todo.begin(), todo.end(), bi));
                switches.push_back(bi);
                vector<int> p = F[bi].inner;
                sort(p.begin(), p.end(), [&](int i, int j) {
                    int a = 0, b = 0;
                    for (int l : outer) {
                        if (F[l].u == i || F[l].v == i) a += int(F[l].key.size());
                        if (F[l].u == j || F[l].v == j) b += int(F[l].key.size());
                    }
                    return a > b;
                });
                F[bi].inner = p;
                freeOrder.insert(freeOrder.end(), p.begin(), p.end());
                stops.push_back((int)freeOrder.size());
            }
            hubOrder = bits(hub);
        }
        try {
            L total = 0;
            for (auto& f : F) {
                L t = L(size(f.inner)) * size(f.key) * pairs(f);
                require(t <= 400000);
                total += t;
                require(total <= 4000000);
            }
            Lplan = Plan{};
            Hplan = Plan{};
            Lplan.compile(*this, F, freeOrder, outer);
            Hplan.compile(*this, F, hubOrder, core);
        } catch (Barrier&) {
            return false;
        }
        return true;
    }
    L sizeLimit(N z) const {
        L s = 1;
        for (int i : bits(z)) {
            s *= dom[i];
            if (s > 5000000) break;
        }
        return s;
    }
    void build() {
        scan();
        for (int r = max(0, level);; r++) {
            require(r <= n - 2);
            if (mode < 0) require(r * 2 <= n);
            if (partition(r)) break;
        }
        int G = P.I.G;
        for (int j = 0; j < (int)F.size(); j++) {
            auto& f = F[j];
            vector<int> coords = f.key;
            coords.insert(coords.end(), f.inner.begin(), f.inner.end());
            coords.push_back(f.u);
            coords.push_back(f.v);
            int t = size(coords);
            vector<vector<int>> entries(t);
            int x[64];
            for (int l = 0; l < (int)P.root.size(); l++)
                if (carrier[l] == j) {
                    auto a = P.root[l];
                    fill(x, x + n, -1);
                    for (U u = a.node; u; u = P.par[u]) x[P.cell[u]] = P.sym[u];
                    auto rec = [&](auto&& self, int i, int k) -> void {
                        if (i == (int)coords.size()) {
                            auto& h = entries[k];
                            if (h.empty() || h.back() != (int)a.g) h.push_back(a.g);
                            return;
                        }
                        int c = coords[i], s = k * dom[c];
                        if (x[c] >= 0)
                            self(self, i + 1, s + x[c]);
                        else
                            for (int b = 0; b < dom[c]; b++) self(self, i + 1, s + b);
                    };
                    rec(rec, 0, 0);
                }
            f.tuples.reserve(t);
            for (auto& row : entries) {
                sort(row.begin(), row.end());
                row.erase(unique(row.begin(), row.end()), row.end());
                int a = (int)f.hits.size();
                f.hits.insert(f.hits.end(), row.begin(), row.end());
                f.tuples.push_back({a, (int)f.hits.size()});
            }
        }
        auto score = [&](const Factor& f, const Tuple& r) {
            L a = 0;
            for (int j = r.first; j < r.last; j++) a += prices[f.hits[j]];
            require(a < 10000000);
            return int(a);
        };
        auto peaks = [&]() {
            int sum = 0;
            for (auto& f : F) {
                f.peak = 0;
                for (auto r : f.tuples) f.peak = max(f.peak, score(f, r));
                sum += f.peak;
            }
            return sum;
        };
        // A joint move on tied maxima. Accept only a net improvement.
        int old = peaks(), mx = 0;
        for (auto& f : F) mx = max(mx, f.peak);
        vector<pair<int, Tuple>> top;
        for (int j = 0; j < (int)F.size(); j++)
            if (F[j].peak == mx && mx)
                for (auto r : F[j].tuples)
                    if (score(F[j], r) == mx) top.push_back({j, r});
        auto prior = prices;
        int cost = 0;
        while (!top.empty() && cost < min(32, old)) {
            vector<int> cnt(G);
            for (auto& t : top)
                for (int l = t.second.first; l < t.second.last; l++) {
                    int g = F[t.first].hits[l];
                    if (prices[g]) ++cnt[g];
                }
            int g = int(max_element(cnt.begin(), cnt.end()) - cnt.begin());
            if (!cnt[g]) break;
            for (int i = 0; i < G; i++)
                if (cnt[i] == cnt[g] && freq[i] > freq[g]) g = i;
            --prices[g];
            cost++;
            top.erase(remove_if(top.begin(), top.end(),
                                [&](auto& t) {
                                    auto& h = F[t.first].hits;
                                    return binary_search(h.begin() + t.second.first, h.begin() + t.second.last, g);
                                }),
                      top.end());
        }
        if (peaks() + cost >= old) {
            prices = prior;
            peaks();
        } else
            pre += cost;
        int upper = 0;
        for (auto& f : F) {
            upper += f.peak;
            require(upper <= 255);  // every message sums disjoint factors
            int s = pairs(f);
            f.mat.resize(f.tuples.size() / s);
            for (int i = 0; i < (int)f.tuples.size(); ++i) {
                int a = i % s / dom[f.v], b = i % dom[f.v], v = score(f, f.tuples[i]);
                f.mat[i / s].set(a, b, v);
                if (f.projected() && f.env.v[a][b] < v) f.env.set(a, b, v);
            }
        }
        N keys = 0;
        for (int j : core)
            for (int i : F[j].key) keys |= N(1) << i;
        coreKeys = bits(keys);
        for (int j : switches) {
            vector<int> o = {F[j].u, F[j].v}, fs;
            for (int k : hubOrder)
                if (k != F[j].u && k != F[j].v) o.push_back(k);
            for (int k : core)
                if (k != j) fs.push_back(k);
            marginal.emplace_back();
            marginal.back().compile(*this, F, o, fs);
        }
        if (!switches.empty() && sizeLimit(keys) <= 150000) {
            Work w;
            w.init(marginal[0]);
            int x[64] = {};
            const Matrix* t[128] = {};
            deck.resize(size(coreKeys));
            for (int k = 0; k < (int)deck.size(); ++k) {
                int a = k;
                for (int j = (int)coreKeys.size() - 1; j >= 0; --j) {
                    int c = coreKeys[j];
                    x[c] = a % dom[c];
                    a /= dom[c];
                }
                for (int j : core) t[j] = F[j].projected() ? &F[j].env : &F[j].mat[id(F[j].key, x)];
                w.solve(t, &deck[k]);
            }
        }
    }
};

static inline int join(const Matrix& a, const Matrix& b, int n) {
    Vec m = _mm_setzero_si128();
    for (int i = 0; i < n; i++)
        m = _mm_max_epu8(m, _mm_add_epi8(_mm_load_si128((const Vec*)a.v[i]), _mm_load_si128((const Vec*)b.v[i])));
    return hi(m);
}
struct Search {
    const Model& M;
    const Args& o;
    int x[64], key[128];
    const Matrix* table[128]{};
    Work left, right;
    vector<Work> partial;
    vector<Matrix> msg;
    vector<Byte> seen;
    vector<int> paid, trail;
    L best = -1;
    int target;
    vector<int> bx;
    N nodes = 0, leaves = 0, cuts = 0, nblock = 0, pass = 0, counts[65]{};
    mutex& out;
    Search(const Model& m, const Args& opt, mutex& mu) : M(m), o(opt), out(mu) {
        left.init(M.Lplan);
        right.init(M.Hplan);
        partial.resize(M.marginal.size());
        msg.resize(partial.size());
        for (size_t j = 0; j < partial.size(); j++) partial[j].init(M.marginal[j]);
        seen.resize(M.prices.size());
        for (int i = 0; i < (int)seen.size(); ++i)
            if (M.prices[i] != M.P.I.val[i] / M.unit) paid.push_back(i);
        target = int(o.th / M.unit + (o.th % M.unit != 0));
    }
    inline bool ok(int d) const {
        for (auto& p : M.P.perms)
            for (int i = 0; i < d; i++) {
                int j = p[i];
                if (j >= d || x[i] < x[j]) break;
                if (x[i] > x[j]) return false;
            }
        return true;
    }
    inline int take(const Step& s) {
        int loss = 0;
        for (int j : s.finish) {
            const auto& f = M.F[j];
            int k = (key[j] * M.dom[f.u] + x[f.u]) * M.dom[f.v] + x[f.v];
            const auto& t = f.tuples[k];
            for (int i = t.first; i < t.last; i++) {
                int g = f.hits[i];
                if (seen[g])
                    loss += M.prices[g];
                else {
                    trail.push_back(g);
                    seen[g] = 1;
                }
            }
        }
        return loss;
    }
    inline void undo(size_t len) {
        while (trail.size() > len) {
            seen[trail.back()] = 0;
            trail.pop_back();
        }
    }
    void report() {
        ++leaves;
        if (!ok(M.n)) return;
        L val = 0;
        for (int g : trail) val += M.P.I.val[g];
        for (int g : paid)
            if (!seen[g]) {
                for (auto& w : M.P.I.wit[g]) {
                    bool hit = true;
                    for (auto a : w)
                        if (x[M.P.rk[a.first]] != a.second) {
                            hit = false;
                            break;
                        }
                    if (hit) {
                        val += M.P.I.val[g];
                        break;
                    }
                }
            }
        if (val < o.th) return;
        if (val > best) {
            best = val;
            bx.assign(x, x + M.n);
            if (!o.list) target = int(val / M.unit + 1);
        }
        if (o.list) {
            lock_guard<mutex> l(out);
            printf("H %lld", (long long)val);
            for (int c = 0; c < M.n; c++) printf(" %d", x[M.P.rk[c]]);
            puts("");
            fflush(stdout);
        }
    }
    // ub includes both current block optima and the separator-independent
    // prepayments. Replacing a free projection cannot increase its bound.
    template <bool final>
    void walk(int pos, int stage, int ub, int component, const Matrix* tail) {
        if (ub < target) return;
        Work& w = final ? right : left;
        if (pos == (int)w.plan->steps.size()) {
            if (final || M.switches.empty()) {
                report();
                return;
            }
        }
        if (!final && stage < (int)M.stops.size() && pos == M.stops[stage]) {
            int j = M.switches[stage];
            auto& f = M.F[j];
            key[j] = M.id(f.inner, x);
            const Matrix& t = f.mat[key[j]];
            int other = ub - component;
            if (t.top + tail->top + other < target) return;
            int tight = join(*tail, t, M.dom[f.u]);
            if (other + tight < target) return;
            ++counts[stage];
            table[j] = &t;
            if (stage + 1 == (int)M.switches.size()) {
                int z = right.solve(table);
                walk<true>(0, 0, other + z, z, nullptr);
            } else {
                const auto& g = M.F[M.switches[stage + 1]];
                Matrix& r = msg[stage + 1];
                partial[stage + 1].solve(table, &r);
                int z = join(r, g.env, M.dom[g.u]);
                walk<false>(pos, stage + 1, other + z, z, &r);
            }
            table[j] = &f.env;
            return;
        }
        const auto& s = w.plan->steps[pos];
        ++nodes;
        int base = ub - w.opt(pos, x);
        Vec v = w.eval(s, x);
        alignas(16) Byte a[16];
        _mm_store_si128((Vec*)a, v);
        int need = max(0, target - base);
        if (need > 255) return;
        unsigned valid = (1u << s.k) - 1;
        if (need) {
            Vec l = _mm_set1_epi8(char(need));
            valid &= _mm_movemask_epi8(_mm_cmpeq_epi8(l, _mm_min_epu8(l, v)));
        }
        size_t len = trail.size();
        while (valid) {
            int k = firstBit(valid);
            valid &= valid - 1;
            x[s.x] = k;
            int b = base + a[k] - take(s);
            if (b >= target) walk<final>(pos + 1, stage, b, component, tail);
            undo(len);
        }
    }
    void visit() {
        ++nblock;
        int bound = int(M.pre);
        for (int j = 0; j < (int)M.F.size(); ++j) {
            auto& f = M.F[j];
            key[j] = M.id(f.key, x);
            table[j] = f.projected() ? &f.env : &f.mat[key[j]];
            bound += table[j]->top;
        }
        if (bound < target) return;
        const Matrix* tail = nullptr;
        int z = 0;
        if (!M.switches.empty()) {
            if (M.deck.empty()) {
                partial[0].solve(table, &msg[0]);
                tail = &msg[0];
            } else
                tail = &M.deck[M.id(M.coreKeys, x)];
            z = join(*tail, M.F[M.switches[0]].env, M.dom[M.F[M.switches[0]].u]);
            for (int j : M.core) bound -= table[j]->top;
            if (bound + z < target) return;
        }
        ++cuts;
        int b = int(M.pre) + left.solve(table) + z;
        if (b >= target) {
            ++pass;
            walk<false>(0, 0, b, z, tail);
        }
    }
    void prefix(int d) {
        ++nodes;
        if (d == M.cut) {
            visit();
            return;
        }
        for (int a = 0; a < M.dom[d]; ++a) {
            x[d] = a;
            if (ok(d + 1)) prefix(d + 1);
        }
    }
};
static bool execute(const Prob& P, const Args& o, const vector<vector<int>>& tasks, N& nodes, N& leaves, L& best,
                    vector<int>& bx) {
    if (mode == 0 || !o.cons.empty() || o.th < 0 || o.th > 1000000000 || !o.done.empty() || o.tl || o.probes ||
        !o.only.empty() || o.eprobe || o.tprobe || tasks.empty())
        return false;
    try {
        double start = now();
        Model M(P);
        M.level = int(tasks[0].size());
        M.build();
        printf("blocks cut %d factors %zu pre %lld unit %lld width %d/%d private %zu interfaces %zu compiled %.3f\n",
               M.cut, M.F.size(), (long long)M.pre, (long long)M.unit, M.Lplan.maxArity, M.Hplan.maxArity,
               M.freeOrder.size(), M.hubOrder.size(), now() - start);
        fflush(stdout);
        mutex mu;
        vector<thread> pool;
        atomic<size_t> next{0};
        N reach = 0, pass = 0, hit[64]{};
        int nt = min(max(o.thr, 1), (int)tasks.size());
        for (int t = 0; t < nt; t++)
            pool.emplace_back([&] {
                Search w(M, o, mu);
                for (;;) {
                    size_t k = next++;
                    if (k >= tasks.size()) break;
                    if ((int)(k % o.parts) != o.part) continue;
                    auto& v = tasks[k];
                    copy(v.begin(), v.end(), w.x);
                    w.prefix(int(v.size()));
                }
                lock_guard<mutex> g(mu);
                nodes += w.nodes;
                leaves += w.leaves;
                if (w.best >= 0 && w.best * SC > best) {
                    best = w.best * SC;
                    bx = w.bx;
                }
                calls += w.nblock;
                reach += w.cuts;
                pass += w.pass;
                for (int i = 0; i < 64; i++) hit[i] += w.counts[i];
            });
        for (auto& t : pool) t.join();
        printf("block nodes %llu evaluations %llu joint %llu pass %llu stages", nodes, calls, reach, pass);
        for (int i = 0; i < (int)M.switches.size(); i++) printf(" %llu", hit[i]);
        puts("");
        return true;
    } catch (const Barrier&) {
        return false;
    }
}
}  // namespace blocks

static int runSolver(int c, char** a) {
    SC = 720;
    blocks::calls = 0;
    blocks::mode = -1;
    backward = 1;
    pairMode = 3;
    useDAG = 1;
    benchStats = 0;
    compressLA = 2;
    pairCalls = 0;
    pairEdges = 0;
    pairCuts = 0;
    Args o;
    double &n0 = o.n0, &n1 = o.n1;
    for (int i = 1; i < c; i++) {
        string k = a[i];
        auto nx = [&] { return string(a[++i]); };
        if (k == "-blocks")
            blocks::mode = stoi(nx());
        else if (k == "-shrink")
            compressLA = stoi(nx());
        else if (k == "-dag")
            useDAG = stoi(nx());
        else if (k == "-stats")
            benchStats = stoi(nx());
        else if (k == "-back")
            backward = stoi(nx());
        else if (k == "-pair")
            pairMode = stoi(nx());
        else if (k == "-t")
            o.th = atoll(nx().c_str());
        else if (k == "-o")
            o.ord = nx();
        else if (k == "-s")
            o.sym = nx();
        else if (k == "-p")
            o.it = stoi(nx());
        else if (k == "-d")
            o.pd = stoi(nx());
        else if (k == "-i")
            o.pit = stoi(nx());
        else if (k == "-n0")
            n0 = stod(nx());
        else if (k == "-n1")
            n1 = stod(nx());
        else if (k == "-l")
            o.tl = stod(nx());
        else if (k == "-j")
            o.thr = stoi(nx());
        else if (k == "-c")
            o.depth = stoi(nx());
        else if (k == "-e")
            o.probes = stoi(nx());
        else if (k == "-f")
            o.done = nx();
        else if (k == "-H")
            o.list = true;
        else if (k == "-F") {
            o.fast = true;
            string z = nx();
            if (z != "0") {
                for (char& q : z)
                    if (q == ',') q = ' ';
                size_t p = 0, u;
                while (p < z.size()) {
                    o.lev.push_back(stoi(z.substr(p), &u));
                    p += u;
                }
            }
        } else if (k == "-A") {
            string z = nx();
            for (char& q : z)
                if (q == ',') q = ' ';
            size_t p = 0, u;
            while (p < z.size()) {
                o.la.push_back(stoi(z.substr(p), &u));
                p += u;
            }
        } else if (k == "-C")
            o.cons = nx();
        else if (k == "-R")
            o.rho = stod(nx());
        else if (k == "-G")
            o.grow = stod(nx());
        else if (k == "-M")
            o.mask = stoull(nx());
        else if (k == "-An")
            o.lans = stoi(nx());
        else if (k == "-Ai")
            o.lait = stoi(nx());
        else if (k == "-q")
            SC = atoll(nx().c_str());
        else if (k == "-P") {
            string z = nx();
            for (char& q : z)
                if (q == ',') q = ' ';
            size_t p = 0, u;
            while (p < z.size()) {
                o.only.push_back(stoi(z.substr(p), &u));
                p += u;
            }
        } else if (k == "-E")
            o.eprobe = stoi(nx());
        else if (k == "-T")
            o.tprobe = stoi(nx());
        else if (k == "-m") {
            string z = nx();
            sscanf(z.c_str(), "%d/%d", &o.part, &o.parts);
        } else
            o.inst = k;
    }
    Prob P;
    P.I = load(o.inst.c_str());
    int n = P.I.n;
    P.ord.resize(n);
    iota(P.ord.begin(), P.ord.end(), 0);
    if (o.ord != "-") {
        string s = o.ord;
        for (char& z : s)
            if (z == ',') z = ' ';
        size_t pos = 0;
        for (int i = 0; i < n; i++) {
            size_t k;
            P.ord[i] = stoi(s.substr(pos), &k);
            pos += k;
        }
    }
    {
        vector<int> q = P.ord;
        sort(q.begin(), q.end());
        for (int i = 0; i < n; i++)
            if (q[i] != i) {
                cerr << "bad order\n";
                return 1;
            }
    }
    if (o.fast && (n > MAXC || *max_element(P.I.dom.begin(), P.I.dom.end()) > 16)) {
        cerr << "table domain limit exceeded\n";
        return 3;
    }
    if ((pairMode != 0 && pairMode != 3 && pairMode != 5) || (compressLA != 2 && compressLA != 0)) {
        cerr << "bad mode\n";
        return 2;
    }
    P.build();
    if (o.sym != "-") {
        ifstream f(o.sym);
        vector<int> p(n);
        while (true) {
            bool ok = true;
            for (int i = 0; i < n; i++)
                if (!(f >> p[i])) {
                    ok = false;
                    break;
                }
            if (!ok) break;
            vector<int> q(n);
            for (int r = 0; r < n; r++) q[r] = P.rk[p[P.ord[r]]];
            P.perms.push_back(q);
        }
    }
    if (!o.cons.empty()) P.loadCons(o.cons.c_str());
    Solver s(P);
    mutex mu;
    s.out = &mu;
    s.list = o.list;
    s.pd = o.pd;
    s.pit = o.pit;
    s.n0 = o.n0;
    s.n1 = o.n1;
    s.tl = o.tl;
    s.t0 = now();
    s.theta = o.th * SC;
    s.lst[0] = P.root;
    L r0 = s.tree(P.root), r1 = o.it ? s.price(P.root, o.it) : r0;
    printf("cells %d groups %d witnesses %zu trie %zu root %.2f priced %.2f time %.1f\n", n, P.I.G, P.root.size(),
           P.par.size(), double(r0) / SC, double(r1) / SC, now() - s.t0);
    fflush(stdout);
    if (o.probes) {
        double m = 0, m2 = 0, h = 0, h2 = 0;
        s.prof.assign(n + 1, 0);
        double t = now();
        int k = 0;
        for (; k < o.probes && (o.tl <= 0 || now() - t < o.tl); k++) {
            double e = s.probe();
            m += e;
            m2 += e * e;
            h += s.tsec;
            h2 += s.tsec * s.tsec;
        }
        o.probes = k;
        h /= k;
        printf("%d probes: %.3g +- %.1g core-hours; ", k, h / 3600, sqrt(max(0.0, h2 / k - h * h) / k) / 3600);
        m /= o.probes;
        double sd = sqrt(max(0.0, m2 / o.probes - m * m) / o.probes);
        printf("estimate %.3g +- %.1g nodes; profile", m, sd);
        for (int d = 0; d <= n; d++) printf(" %.1e", s.prof[d] / o.probes);
        printf(" (%.0fs)\n", now() - t);
        return 0;
    }
    N nodes = 0, leaves = 0;
    L best = -1;
    vector<int> bx;
    bool to = false;
    if (r1 >= s.theta) {
        if (o.depth <= 0 && o.parts == 1 && blocks::execute(P, o, {{}}, nodes, leaves, best, bx)) {
        } else if (o.fast && o.depth <= 0) {
            Fast f(P);
            f.out = &mu;
            f.list = o.list;
            f.pd = 0;
            f.pit = o.pit;
            f.n0 = o.n0;
            f.n1 = o.n1;
            f.theta = s.theta;
            f.R = s.R;
            f.w = s.w;
            f.lev = o.lev;
            f.la = o.la;
            f.lans = o.lans;
            f.lait = o.lait;
            f.tl = o.tl;
            f.t0 = s.t0;
            f.runFast({});
            nodes = f.nodes;
            leaves = f.leaves;
            best = f.best;
            bx = f.bestx;
            to = f.timeout;
            printf("tables %llu in %.2f s\n", (unsigned long long)f.tabs, f.ttab);
        } else if (o.depth <= 0 || o.depth >= n) {
            s.dfs(0, 0);
            nodes = s.nodes;
            leaves = s.leaves;
            best = s.best;
            bx = s.bestx;
            to = s.timeout;
        } else {  // tasks are the surviving prefixes of a fixed length; results are appended to a log so that a run can be resumed
            vector<vector<int>> T;
            auto fh = [](const string& f) {
                ifstream z(f, ios::binary);
                N h = 1469598103934665603ULL;
                char b;
                while (z.get(b)) {
                    h ^= (unsigned char)b;
                    h *= 1099511628211ULL;
                }
                return h;
            };
            char hx[40];
            snprintf(hx, 40, "%016llx", (unsigned long long)(fh(o.inst) ^ (fh(o.sym) * 31)));
            string cf = o.inst + ".tasks" + to_string(o.depth) + "_" + to_string(o.th) + "_" + o.ord + "_" + hx;
            cf += o.cons.empty() ? "_v2free" : "_v2cnf" + to_string(fh(o.cons));
            for (int q : o.only) cf += "_P" + to_string(q);
            s.only = o.only;
            {
                ifstream f(cf);
                size_t m;
                if (f >> m) {
                    for (size_t i = 0; i < m; i++) {
                        vector<int> p(o.depth);
                        for (int& q : p) f >> q;
                        T.push_back(p);
                    }
                    if (!f) T.clear();
                }
            }
            if (T.empty()) {
                s.collect = o.depth;
                s.dfs(0, 0);
                if (s.timeout) {
                    printf("INCOMPLETE prefix collection timed out\n");
                    return 0;
                }
                T = s.tasks;
                s.collect = 0;
                nodes = s.nodes;
                ofstream f(cf);
                f << T.size() << "\n";
                for (auto& p : T) {
                    for (int q : p) f << q << ' ';
                    f << "\n";
                }
            }
            // spread neighbouring prefixes
            mt19937 g(7);
            shuffle(T.begin(), T.end(), g);
            vector<char> dn(T.size(), 0);
            vector<N> tn(T.size(), 0);
            N lh = 1469598103934665603ULL;
            for (auto& p : T)
                for (int q : p) {
                    lh ^= (unsigned)(q + 1);
                    lh *= 1099511628211ULL;
                }  // identifies the ordered list of prefixes
            char lx[24];
            snprintf(lx, 24, "%016llx", (unsigned long long)lh);
            string key = "# " + cf + (o.list ? " list" : " prove") + " prefixes " + lx;
            bool fresh = true;
            if (!o.done.empty()) {
                ifstream f(o.done);
                string h;
                if (getline(f, h)) {
                    fresh = false;
                    if (h != key) {
                        fprintf(stderr, "log %s belongs to another run; use a new file\n", o.done.c_str());
                        exit(4);
                    }
                }
                size_t k, NT;
                N x;
                L b;
                string e;
                while (f >> k >> NT >> x >> b >> e)
                    if (NT == T.size() && k < T.size() && e == "ok") {
                        dn[k] = 1;
                        tn[k] = x;
                        best = max(best, b);
                    }
            }
            if (o.eprobe) {
                Fast z(P);
                z.out = &mu;
                z.pd = o.pd;
                z.pit = o.pit;
                z.n0 = o.n0;
                z.n1 = o.n1;
                z.theta = s.theta;
                z.R = s.R;
                z.w = s.w;
                z.lev = o.lev;
                z.la = o.la;
                z.lans = o.lans;
                z.lait = o.lait;
                z.probing = true;
                mt19937_64 g2(4242);
                double a = 0, b = 0, an = 0;
                int q = 0;
                double t1 = now();
                vector<double> per;
                for (; q < o.eprobe && (o.tl <= 0 || now() - t1 < o.tl); q++) {
                    z.et = 0;
                    z.en = 0;
                    z.PW = T.size();
                    z.runFast(T[g2() % T.size()]);
                    a += z.et;
                    b += z.et * z.et;
                    an += z.en;
                    per.push_back(z.et);
                }
                a /= q;
                double sd = sqrt(max(0.0, b / q - a * a) / q);
                sort(per.begin(), per.end());
                printf(
                    "estimate from %d dives over %zu tasks: %.4g +- %.2g core-hours, %.3g nodes; median dive %.3g, top "
                    "dive share %.2f (%.0fs)\n",
                    q, T.size(), a / 3600, sd / 3600, an / q, per[q / 2] / 3600, per.back() / (a * q), now() - t1);
                return 0;
            }
            if (o.tprobe) {
                Fast z(P);
                z.out = &mu;
                z.pd = o.pd;
                z.pit = o.pit;
                z.n0 = o.n0;
                z.n1 = o.n1;
                z.theta = s.theta;
                z.R = s.R;
                z.w = s.w;
                z.lev = o.lev;
                z.la = o.la;
                z.lans = o.lans;
                z.lait = o.lait;
                double a = 0, b = 0, m = 0;
                int q = 0;
                double t1 = now(), big = 0;
                for (; q < o.tprobe && q < (int)T.size() && (o.tl <= 0 || now() - t1 < o.tl); q++) {
                    double t2 = now();
                    z.runFast(T[q]);
                    double e = now() - t2;
                    a += e;
                    b += e * e;
                    m = z.nodes;
                    big = max(big, e);
                }
                a /= q;
                double sd = sqrt(max(0.0, b / q - a * a) / q);
                printf(
                    "task sample %d of %zu: %.4f +- %.4f s each (max %.2f), total %.4g +- %.2g core-hours, %.3g nodes, "
                    "%.2g s in tables, setup %.0fs\n",
                    q, T.size(), a, sd, big, a * T.size() / 3600, sd * T.size() / 3600, m / q * T.size(), z.ttab,
                    t1 - s.t0);
                return 0;
            }
            if (!blocks::execute(P, o, T, nodes, leaves, best, bx)) {
                ofstream lg;
                if (!o.done.empty()) {
                    lg.open(o.done, ios::app);
                    if (fresh) lg << key << endl;
                }
                atomic<size_t> nx{0};
                atomic<L> th{s.theta};
                size_t fin = 0;
                double t0 = now(), lp = t0;
                vector<thread> V;
                size_t mine = 0, old = 0;
                for (size_t k = 0; k < T.size(); k++)
                    if ((int)(k % o.parts) == o.part) {
                        ++mine;
                        old += dn[k];
                    }
                printf("tasks %zu (this part %zu, already done %zu)\n", T.size(), mine, old);
                fflush(stdout);
                // Pieces of a split task go to the front of the queue; a task is logged when its last piece is closed.
                struct Piece {
                    vector<int> p;
                    size_t id;
                    int gen;
                };
                vector<Piece> Q;
                vector<int> pend(T.size(), 0);
                vector<L> tb(T.size(), -1);
                condition_variable cv;
                int busy = 0;
                size_t splits = 0, pieces = 0;
                auto adaptive = [&] {
                    Fast z(P);
                    z.lev = o.lev;
                    z.la = o.la;
                    z.lans = o.lans;
                    z.lait = o.lait;
                    z.out = &mu;
                    z.list = o.list;
                    z.pd = o.pd;
                    z.pit = o.pit;
                    z.n0 = o.n0;
                    z.n1 = o.n1;
                    z.theta = s.theta;
                    z.R = s.R;
                    z.w = s.w;
                    z.rho = o.rho;
                    z.mask = o.mask;
                    for (;;) {
                        Piece c;
                        {
                            unique_lock<mutex> q(mu);
                            for (;;) {
                                if (!Q.empty()) {
                                    c = Q.back();
                                    Q.pop_back();
                                    break;
                                }
                                size_t k;
                                bool got = false;
                                while ((k = nx) < T.size()) {
                                    ++nx;
                                    if ((int)(k % o.parts) == o.part && !dn[k]) {
                                        got = true;
                                        break;
                                    }
                                }
                                if (got) {
                                    if (o.tl > 0 && now() - t0 > o.tl) {
                                        to = true;
                                        nx = T.size();
                                        got = false;
                                    } else {
                                        c = {T[k], k, 0};
                                        pend[k] = 1;
                                        break;
                                    }
                                }
                                if (!busy) {
                                    cv.notify_all();
                                    return;
                                }
                                cv.wait(q);
                            }
                            ++busy;
                            ++pieces;
                            if (!o.list) z.theta = th;
                        }
                        z.nodes = 0;
                        z.leaves = 0;
                        z.best = -1;
                        z.rho = o.rho * pow(o.grow, c.gen);
                        z.over = z.timeout = false;
                        z.rest_.clear();
                        z.droot = (int)c.p.size() < n - 3 ? (int)c.p.size() : -1;
                        z.runFast(c.p);
                        lock_guard<mutex> q(mu);
                        --busy;
                        tn[c.id] += z.nodes;
                        leaves += z.leaves;
                        tb[c.id] = max(tb[c.id], z.best);
                        if (z.best > best) {
                            best = z.best;
                            bx = z.bestx;
                        }
                        if (!o.list && z.theta > th) th = z.theta;
                        if (z.over) {
                            ++splits;
                            for (size_t i = z.rest_.size(); i-- > 0;) {
                                auto p = c.p;
                                p.push_back(z.rest_[i]);
                                Q.push_back({p, c.id, c.gen + 1});
                                ++pend[c.id];
                            }
                        }
                        if (!--pend[c.id]) {
                            dn[c.id] = 1;
                            ++fin;
                            if (lg) {
                                lg << c.id << ' ' << T.size() << ' ' << tn[c.id] << ' ' << tb[c.id] << " ok\n";
                                lg.flush();
                            }
                        }
                        cv.notify_all();
                        if (now() - lp > 30) {
                            lp = now();
                            fprintf(stderr, "%zu/%zu tasks, %zu pieces, %zu splits, %.0f s, about %.1f h left\n",
                                    fin + old, mine, pieces, splits, lp - t0,
                                    (lp - t0) / max<size_t>(1, fin) * (mine - old - fin) / 3600);
                        }
                    }
                };
                if (o.rho > 0 && o.fast)
                    for (int w = 0; w < o.thr; w++) V.emplace_back(adaptive);
                else
                    for (int w = 0; w < o.thr; w++)
                        V.emplace_back([&] {
                            Fast z(P);
                            z.lev = o.lev;
                            z.la = o.la;
                            z.lans = o.lans;
                            z.lait = o.lait;
                            z.out = &mu;
                            z.list = o.list;
                            z.pd = o.pd;
                            z.pit = o.pit;
                            z.n0 = o.n0;
                            z.n1 = o.n1;
                            z.theta = s.theta;
                            z.R = s.R;
                            z.w = s.w;
                            z.d0 = o.depth - 0;
                            for (;;) {
                                size_t k = nx++;
                                if (k >= T.size()) break;
                                if ((int)(k % o.parts) != o.part || dn[k]) continue;
                                if (o.tl > 0 && now() - t0 > o.tl) {
                                    lock_guard<mutex> q(mu);
                                    to = true;
                                    break;
                                }
                                z.nodes = 0;
                                z.leaves = 0;
                                z.best = -1;
                                if (!o.list) z.theta = th;
                                z.d0 = 0;
                                if (o.fast)
                                    z.runFast(T[k]);
                                else
                                    z.runTask(T[k]);
                                lock_guard<mutex> q(mu);
                                dn[k] = 1;
                                tn[k] = z.nodes;
                                leaves += z.leaves;
                                if (z.best > best) {
                                    best = z.best;
                                    bx = z.bestx;
                                }
                                if (!o.list && z.theta > th) th = z.theta;
                                if (lg) {
                                    lg << k << ' ' << T.size() << ' ' << z.nodes << ' ' << z.best << " ok\n";
                                    lg.flush();
                                }
                                ++fin;
                                if (now() - lp > 30) {
                                    lp = now();
                                    fprintf(stderr, "%zu/%zu tasks, %.0f s, about %.1f h left\n", fin + old, mine,
                                            lp - t0, (lp - t0) / fin * (mine - old - fin) / 3600);
                                }
                            }
                        });
                for (auto& t : V) t.join();
                if (o.rho > 0) printf("pieces %zu splits %zu\n", pieces, splits);
                for (size_t k = 0; k < T.size(); k++) {
                    nodes += tn[k];
                    if ((int)(k % o.parts) == o.part && !dn[k]) to = true;
                }
            }
        }
    }
    printf("%s best %lld threshold %lld nodes %llu leaves %llu time %.2f\n", to ? "INCOMPLETE" : "COMPLETE",
           (long long)(best < 0 ? -1 : best / SC), (long long)o.th, (unsigned long long)nodes,
           (unsigned long long)leaves, now() - s.t0);
    if (pairMode)
        printf("pair mode %d calls %llu cuts %llu edges %llu\n", pairMode, pairCalls.load(), pairCuts.load(),
               pairEdges.load());
    if (best >= 0 && !bx.empty()) {
        printf("x");
        for (int i = 0; i < n; i++) printf(" %d", bx[P.rk[i]]);
        puts("");
        fflush(stdout);
    }

    return 0;
}
int main(int argc, char** argv) { return runSolver(argc, argv); }
