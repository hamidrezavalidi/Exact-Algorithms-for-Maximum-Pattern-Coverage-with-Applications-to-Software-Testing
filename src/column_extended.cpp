// Exact column solver for pairwise software testing.
//
// Finds N valid tests that cover the largest possible number of value pairs. A column holds the values of one
// parameter in all N tests. The solver searches over columns and bounds the pairs that two columns must lose.
//
// This version adds bounds for special structures of the parameters. They are explained and proved in
// docs/extended_bounds.md. All bounds of column.cpp are included.
//
// Build: g++ -O3 -march=native -std=c++17 -pthread column_extended.cpp -o column_extended   (needs AVX2)
// Usage: column_extended MODEL N [--jobs THREADS] [--plain] [--trace] [--no-triples] [--no-repeat] [--no-prices] [--no-split]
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
#include <functional>
#include <algorithm>
#include <array>
#include <chrono>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <random>
#include <map>
#include <memory>
#include <vector>
#include <thread>
#include <atomic>
#include <mutex>
#include <immintrin.h>
namespace agreement10 {
inline unsigned firstbit(unsigned v) {
#ifdef _MSC_VER
    unsigned long result;
    _BitScanForward(&result, v);
    return unsigned(result);
#else
    return __builtin_ctz(v);
#endif
}
#ifndef _MSC_VER
#define __popcnt __builtin_popcount
#define __popcnt64 __builtin_popcountll
#endif
using namespace std;
constexpr int N = 10, M = (1 << N) - 1, E = N * (N - 1) / 2, Q = 10000;
using I = long long;
using B = array<int, 5>;
mutex execution;
once_flag initialized;
auto startTime = chrono::steady_clock::now();
double elapsed() { return chrono::duration<double>(chrono::steady_clock::now() - startTime).count(); }
// Canonical prefixes modulo row and equal-size column permutations.
// The smallest mask tuple in each orbit has all weight-five orientations
// ending in zero, is sorted within size classes, and is canonical on each
// prefix. The extra minimal() test tries the remaining balanced flips.
bool canonical(B a, int d) {
    B p = {0, 1, 2, 3, 4};
    while (next_permutation(p.begin(), p.begin() + d)) {
        bool ok = true;
        for (int j = 0; j < d; j++)
            if (__popcnt(a[p[j]]) != __popcnt(a[j])) {
                ok = false;
                break;
            }
        if (!ok) continue;
        int row[N] = {};
        for (int j = 0; j < d; j++)
            for (int k = 0; k < N; k++) row[k] = row[k] * 2 + ((a[p[j]] >> k) & 1);
        sort(row, row + N, greater<int>());
        for (int j = 0; j < d; j++) {
            int x = 0;
            for (int k = 0; k < N; k++) x |= ((row[k] >> (d - j - 1)) & 1) << k;
            if (x < a[j]) return false;
            if (x > a[j]) break;
        }
    }
    return true;
}
vector<B> bin() {
    vector<B> prev(1);
    for (int d = 1; d <= 5; d++) {
        vector<B> next;
        for (B b : prev) {
            int t = 0;
            for (int i = 0; i < d - 1; i++) t |= b[i] ^ (b[i] >> 1);
            int low = d > 1 ? __popcnt(b[d - 2]) : 1;
            for (int j = 1; j < M; j++) {
                int h = __popcnt(j);
                if (h == 5 && j > 511) continue;
                if (h < low || h > N / 2 || ((j >> 1) & ~j & ~t)) continue;
                if (d > 1 && h == low && j < b[d - 2]) continue;
                b[d - 1] = j;
                if (canonical(b, d)) next.push_back(b);
            }
        }
        swap(next, prev);
    }
    return prev;
}

using Byte = unsigned char;
struct Option {
    int d;
    array<int, 6> parts;
    unsigned long long edges = 0;
};
struct Pool {
    int d, sz;
    vector<Option> o;
    vector<Byte> val[512], u;
    void init(int k) {
        d = k;
        Option v{};
        v.d = k;
        auto rec = [&](auto&& f, int t, int g) -> void {
            if (t == N) {
                if (g == d) {
                    v.edges = 0;
                    for (int a : v.parts)
                        if (a)
                            for (int p = 0, e = 0; p < N; p++)
                                for (int q = 0; q < p; q++, e++)
                                    if ((a >> p & 1) && (a >> q & 1)) v.edges |= 1ULL << e;
                    o.push_back(v);
                }
                return;
            }
            for (int j = 0; j < min(d, g + 1); j++) {
                v.parts[j] |= 1 << t;
                f(f, t + 1, max(j + 1, g));
                v.parts[j] ^= 1 << t;
            }
        };
        rec(rec, 0, 0);
        sz = ((int)o.size() + 31) & ~31;
        u.resize(sz);
        for (int b = 1; b < 512; b++) {
            val[b].resize(sz, 32);
            int k = 0;
            for (auto& v : o) {
                int z = min(N, 2 * d);
                for (int t : v.parts) z -= (t & b) != 0, z -= (t & ~b) != 0;
                val[b][k++] = Byte(z);
            }
        }
    }
} P[7];
using V = array<float, 45>;
int edge[1024][45], deg[1024];
using U = unsigned long long;
constexpr U hi = 1ULL | (1ULL << 2) | (1ULL << 5) | (1ULL << 9) | (1ULL << 14) | (1ULL << 20) | (1ULL << 27) |
                 (1ULL << 35) | (1ULL << 44);
constexpr U lo = ((1ULL << 45) - 1) ^ hi;
// One triangular bit field per later row. The high bit or the carry
// from the lower bits tells whether some earlier row agrees on both columns.
inline int loss(U a, U b) {
    U c = a & b;
    return __popcnt64((((c & lo) + lo) | c) & hi);
}
void init() {
    for (int d = 3; d <= 4; d++) P[d].init(d);
    for (int i = 1; i <= M; i++) {
        for (int j = 0, e = 0; j < 10; j++)
            for (int k = 0; k < j; k++, e++)
                if ((i >> j & 1) && (i >> k & 1)) edge[i][deg[i]++] = e;
    }
}
int target;
constexpr int R = 60, S = 7200;
int W[2][1024];
using D = unsigned short;
int H = 0;
// For every T-T or T-Q pair compute its exact reduced cost
// S*loss - 2<W_i,W_j> - (T-T ? H : 0). H is the minimum T-T
// residual before subtraction, using one representative per size profile.
// Every table entry is checked for nonnegativity before any search.
struct Row {
    vector<D> t, q;
    void make(int j) {
        if (!t.empty()) return;
        auto& a = P[3].o[j];
        int f[1024] = {};
        for (int i : a.parts)
            if (i)
                for (int r = 1; r <= M; r++) {
                    int x = __popcnt(i & r);
                    f[r] += x * (x - 1) * W[0][i];
                }
        for (int d = 0; d < 2; d++) {
            auto& p = P[3 + d];
            auto& v = d ? q : t;
            v.resize(p.sz);
            int a2[1024] = {};
            for (int h = 1; h <= M; h++) a2[h] = f[h] * W[d][h];
            for (int i = 0; i < int(p.o.size()); i++) {
                auto& b = p.o[i];
                auto& b1 = b.parts;
                int z = loss(a.edges, b.edges) * S - a2[b1[0]] - a2[b1[1]] - a2[b1[2]] - a2[b1[3]];
                if (z < 0 || (!d && z < H) || z > 131070 || (z & 1)) abort();
                v[i] = D((z - (d ? 0 : H)) / 2);
            }
        }
    }
};
vector<Row> rows;
// Tuned only on the finite collision inequalities of the alphabet sizes.
// These are candidate integer features, not trusted bounds. Row::make
// rejects any violation in the full Cartesian product of shape tables.
constexpr int weights[2][11] = {{0, 0, 66, 50, 36, 32, 29, 25, 25}, {0, 0, 80, 52, 44, 38, 37, 41}};
unsigned short key[1 << 20];
void setup() {
    init();
    for (int d = 0; d < 2; d++)
        for (int i = 1; i <= M; i++) W[d][i] = weights[d][__popcnt(i)];
    for (int i = 0; i < int(P[3].o.size()); i++) {
        auto& a = P[3].o[i].parts;
        key[(a[0] << 10) | a[1]] = static_cast<unsigned short>(i);
    }
    rows.resize(P[3].o.size());
    int mn = 99999;
    map<array<int, 3>, int> prof;
    for (int i = 0; i < int(P[3].o.size()); i++) {
        auto& p = P[3].o[i];
        array<int, 3> v{int(__popcnt(p.parts[0])), int(__popcnt(p.parts[1])), int(__popcnt(p.parts[2]))};
        sort(v.begin(), v.end());
        prof[v] = i;
    }
    for (auto [a, i] : prof) {
        rows[i].make(i);
        mn = min(mn, 2 * int(*min_element(rows[i].t.begin(), rows[i].t.begin() + int(P[3].o.size()))));
        rows[i] = Row{};
    }
    H = mn;
}
using Y = __m256i;
inline Y splat(int v) { return _mm256_set1_epi16(short(v)); }
inline Y get(const D* p) { return _mm256_loadu_si256((const Y*)p); }
inline void store(D* p, Y v) { _mm256_storeu_si256((Y*)p, v); }
constexpr int Nt = 9344, Nq = 34112;
struct Qitem {
    int id, p;
};
bool minimal(B a) {
    int s = 0;
    while (s < 5 && __popcnt(a[s]) < 5) ++s;
    for (int flags = 1; flags < (1 << (5 - s)); flags++) {
        B x = a;
        for (int j = s; j < 5; j++)
            if (flags >> (j - s) & 1) x[j] ^= M;
        B p = {0, 1, 2, 3, 4};
        do {
            bool ok = true;
            for (int j = 0; j < 5; j++)
                if (__popcnt(x[p[j]]) != __popcnt(a[j])) {
                    ok = false;
                    break;
                }
            if (!ok) continue;
            int row[10] = {};
            for (int j = 0; j < 5; j++)
                for (int k = 0; k < 10; k++) row[k] = row[k] * 2 + ((x[p[j]] >> k) & 1);
            sort(row, row + 10, greater<int>());
            for (int j = 0; j < 5; j++) {
                int y = 0;
                for (int k = 0; k < 10; k++) y |= ((row[k] >> (4 - j)) & 1) << k;
                if (y < a[j]) return false;
                if (y > a[j]) break;
            }
        } while (next_permutation(p.begin(), p.end()));
    }
    return true;
}

// Precompute min (v-s)^2 independently for one row pair. The sum s
// includes zero or one contribution from Q and each of n unchosen T's.
// Every possible class size is allowed. v lies in [-396,360].
int penalty[7][1024];
void penalties() {
    for (int n = 0; n <= 6; n++)
        for (int t = 0; t < 1024; t++) {
            int v = t - 640, q = v * v;
            if (n) q = min(q, penalty[n - 1][t]);
            for (int s = 2; s <= (n ? 8 : 7); s++) {
                int u = W[n ? 0 : 1][(1 << s) - 1];
                if (t >= u) q = min(q, n ? penalty[n - 1][t - u] : (v - u) * (v - u));
            }
            penalty[n][t] = q;
        }
}

// Rows may move if the multiset of binary cuts (up to complement) is
// unchanged. Reorder the three image blocks by first appearance to
// recover the unlabelled ternary shape from its first two blocks.
struct Automorphism {
    D map[1024];
    int image(int id) const {
        auto& x = P[3].o[id].parts;
        int a = map[x[0]], b = map[x[1]], c = map[x[2]];
        if (b & 1)
            swap(a, b);
        else if (c & 1)
            swap(a, c);
        if ((c & -c) < (b & -b)) swap(b, c);
        return key[(a << 10) | b];
    }
};
// For 4 blocks of an even number of rows there is a grouping into
// two pairs of even total sizes. For 3 blocks there is an even block.
// Both reduced-cost pricing oracles therefore share the same splits.
struct Offer {
    int cost = 0x3fffffff;
    int p[4]{};
};
struct Even {
    struct Part {
        int a, b;
    };
    struct Range {
        int u, start, end;
    };
    vector<Part> pieces;
    vector<Range> ranges;
    Even() {
        for (int u = 1; u < M; u++)
            if (!(__popcnt(u) & 1)) {
                int start = int(pieces.size());
                for (int x = (u - 1) & u; x; x = (x - 1) & u) {
                    if (x < (u ^ x)) break;
                    pieces.push_back({x, u ^ x});
                }
                ranges.push_back({u, start, int(pieces.size())});
            }
    }
    void price(const int* z, const int* mono, Offer* out) const {
        int g[1024], h[1024], part[1024], arg[1024];
        // Add the largest row of a mask to the rows at smaller indices.
        // prev stores its contribution, cost stores all internal row pairs.
        int cost[1024], prev[512];
        cost[0] = prev[0] = 0;
        for (int i = 0, m = 1; i < 10; i++, m *= 2) {
            const int* val = z + i * (i - 1) / 2;
            cost[m] = 0;
            for (int j = 1; j < m; j++) {
                int h = prev[j] = prev[j & (j - 1)] + val[firstbit(j)];
                cost[m + j] = h + cost[j];
            }
        }
        for (int x = 1; x <= M; x++) {
            int v = cost[x];
            int a = W[0][x], b = W[1][x];
            g[x] = mono[x] + a * (2 * v - deg[x] * a);
            h[x] = mono[x] + b * (2 * v - deg[x] * b);
        }
        for (auto r : ranges) {
            int mt = 0x3fffffff, mq = 0x3fffffff, at = 0, aq = 0;
            for (int i = r.start; i < r.end; i++) {
                auto [a, b] = pieces[i];
                int t = g[a] + g[b], q = h[a] + h[b];
                if (t < mt) {
                    mt = t;
                    at = a;
                }
                if (q < mq) {
                    mq = q;
                    aq = a;
                }
            }
            int u = r.u, v = M ^ u;
            int t = mt + g[v];
            if (t < out[0].cost) out[0] = Offer{t, {at, u ^ at, v, 0}};
            if (u < v) {
                arg[v] = aq;
                part[v] = mq;
            } else if (mq + part[u] < out[1].cost)
                out[1] = Offer{mq + part[u], {aq, u ^ aq, arg[u], v ^ arg[u]}};
        }
    }
};

struct Worker {
    bool use_symmetry = false;
    vector<Automorphism> group;
    vector<int> fix[7];
    int par[E], fsize[E];
    int root(int i) {
        while (par[i] != i) i = par[i] = par[par[i]];
        return i;
    }
    void link(int i, int j) {
        i = root(i);
        j = root(j);
        if (i != j) par[i] = j;
    }
    // The distance and row signature tests only filter candidates. Check
    // the actual unordered cuts before admitting any permutation. A capped
    // subset suffices. Its induced orbits on row pairs are maintained by DSU.
    void orbit(B b) {
        group.clear();
        fix[6].clear();
        int row[N] = {};
        for (int j = 0; j < N; j++)
            for (int k = 0; k < 5; k++) row[j] |= ((b[k] >> j) & 1) << k;
        B orig = b;
        for (auto& x : orig) x = min(x, M ^ x);
        sort(orig.begin(), orig.end());
        for (int j = 0; j < E; j++) par[j] = j;
        int L[N][N], sig[N][6] = {}, p[N];
        for (int j = 0; j < N; j++)
            for (int k = 0; k < N; k++) ++sig[j][L[j][k] = __popcnt(row[j] ^ row[k])];
        auto rec = [&](auto&& self, int i, int mask) -> void {
            if (group.size() >= 256) return;
            if (i < N) {
                for (int s = mask; s; s &= s - 1) {
                    int choice = int(firstbit(s));
                    if (memcmp(sig[i], sig[choice], sizeof(sig[i]))) continue;
                    int h = 0;
                    for (; h < i; h++)
                        if (L[i][h] != L[choice][p[h]]) break;
                    if (h == i) {
                        p[i] = choice;
                        self(self, i + 1, mask ^ (1 << choice));
                    }
                }
                return;
            }
            B img{};
            for (int j = 0; j < 5; j++) {
                int v = 0;
                for (int k = 0; k < N; k++) v |= ((b[j] >> k) & 1) << p[k];
                img[j] = min(v, M ^ v);
            }
            sort(img.begin(), img.end());
            if (img != orig) return;
            int first = 0;
            while (first < N && p[first] == first) first++;
            if (first == N) return;
            fix[6].push_back(int(group.size()));
            group.emplace_back();
            auto& g = group.back();
            g.map[0] = 0;
            for (int h = 0; h < N; h++)
                for (int a = 0; a < (1 << h); a++) g.map[a | (1 << h)] = D(g.map[a] | (1 << p[h]));
            for (int j = 1, h = 0; j < N; j++)
                for (int k = 0; k < j; k++, h++) {
                    int x = max(p[j], p[k]), y = min(p[j], p[k]);
                    link(h, x * (x - 1) / 2 + y);
                }
        };
        rec(rec, 0, M);
        if (group.empty()) return;
        fill(fsize, fsize + E, 0);
        for (int j = 0; j < E; j++) {
            int a = root(j);
            ++fsize[a];
            par[j] = a;
        }
    }
    void project(V& v) {
        if (group.empty()) return;
        V sum{};
        for (int j = 0; j < E; j++) sum[par[j]] += v[j];
        for (int j = 0; j < E; j++) v[j] = sum[par[j]] / float(fsize[par[j]]);
    }
    // All branches use exactly invariant integer prices, regardless of how
    // floating-point optimization obtains the proposal. Reprice after this.
    void enforce() {
        if (group.empty()) return;
        int sum[E] = {};
        for (int j = 0; j < E; j++) {
            sum[par[j]] += zcost[6][j];
        }
        for (int j = 0; j < E; j++) {
            int a = par[j];
            zcost[6][j] = (sum[a] + fsize[a] / 2) / fsize[a];
        }
    }
    // Choose the lexicographically least traversal over the group generated
    // by admitted permutations. If a permutation fixes previous pivots but
    // maps this one to a smaller index, an earlier tie improves or this pivot
    // does. The smaller image need not itself survive earlier tie restrictions.
    bool keep(int n, int id) {
        auto& after = fix[n - 1];
        after.clear();
        for (int i : fix[n]) {
            int j = group[i].image(id);
            if (j < id) return false;
            if (j == id) after.push_back(i);
        }
        return true;
    }

    vector<Qitem> qlist;
    vector<Qitem> active[7];
    int qmin[7];
    Byte unary[2][Nq];
    int add(B b, int d) {
        auto& a = P[d + 3];
        Byte* t = unary[d];
        const Byte* p[5];
        for (int j = 0; j < 5; j++) p[j] = a.val[min(b[j], M ^ b[j])].data();
        auto mn = _mm256_set1_epi8(127);
        for (int i = 0; i < a.sz; i += 32) {
            auto x = _mm256_setzero_si256();
            for (int j = 0; j < 5; j++) x = _mm256_add_epi8(x, _mm256_loadu_si256((const Y*)(p[j] + i)));
            _mm256_storeu_si256((Y*)(t + i), x);
            mn = _mm256_min_epu8(mn, x);
        }
        Byte s[32];
        _mm256_storeu_si256((Y*)s, mn);
        return *min_element(s, s + 32);
    }
    int zcost[7][45];

    struct Layer {
        D t[Nt];
        int ids[Nt];
    };
    Layer layers[7];
    int chosen[7];
    int vals[2][Nq], minval[2];
    long long tot = 0;
    struct Vertex {
        int t, q;
        float a;
        V x{};
    };
    // Floating point proposes prices only. Each trial z is integral,
    // including the final evaluation. The dual gap is an exact sum of
    // reduced unary costs, reduced pair costs and ||sum W - z||^2.
    int fwprices(int cost, B bb) {
        static const Even calc;
        int mono[1024]{};
        for (int x = 1; x <= M; x++) {
            int k = 0;
            for (int y : bb) k += !(x & y) || !(x & ~y);
            mono[x] = S * k;
        }

        int count[E] = {}, t = 0;
        for (int i = 1, e = 0; i < N; i++)
            for (int j = 0; j < i; j++, e++)
                for (int b : bb)
                    if (!(((b >> i) ^ (b >> j)) & 1)) {
                        count[e]++;
                        t++;
                    }
        int intercept = 79 + (t * 15 + E / 2) / E;
        V y{}, profit{};
        for (int j = 0; j < E; j++) y[j] = float(intercept - 15 * count[j]);
        // Cached twice-Gram columns give the objective slopes after any
        // exchange between two active vertices. This only affects proposals.
        float gram[40][40], gradient[40];
        vector<Vertex> hull;
        hull.reserve(40);
        int best = -100000000;
        for (int round = 0; round < 40; round++) {
            int z[E];
            int low = S * cost + 15 * H;
            for (int j = 0; j < 45; j++) {
                z[j] = int(max(0.f, min(360.f, y[j] + .5f)));
                low -= z[j] * z[j];
            }
            Vertex p0{};
            p0.a = 0;
            Offer o[2];
            calc.price(z, mono, o);
            for (int d = 0; d < 2; d++) {
                int f = d ? 1 : 6;
                low += o[d].cost * f;
                int tag = 0;
                for (int b = 0; b < 4; b++)
                    if (int v = o[d].p[b]) {
                        for (int x = v; x; x &= x - 1) tag |= b << (2 * int(firstbit(x)));
                        int a = W[d][v];
                        p0.a += (mono[v] - deg[v] * a * a) * f;
                        for (int j = 0; j < deg[v]; j++) p0.x[edge[v][j]] += a * f;
                    }
                (d ? p0.q : p0.t) = tag;
            }

            if (low > target * S) return -1;
            if (low > best) {
                best = low;
                for (int j = 0; j < E; j++) zcost[6][j] = z[j];
            }
            if (round == 39) break;
            if (round == 0 && use_symmetry) orbit(bb);
            if (use_symmetry) project(p0.x);
            if (round == 0) y = p0.x, profit[0] = 1;
            bool dup = false;
            for (auto& h : hull)
                if (h.t == p0.t && h.q == p0.q) dup = true;
            int h = int(hull.size());
            if (!dup) {
                hull.push_back(p0);
                for (int i = 0; i <= h; i++) {
                    float s = 0;
                    for (int j = 0; j < E; j++) s += p0.x[j] * hull[i].x[j];
                    gram[i][h] = gram[h][i] = 2 * s;
                }
                ++h;
            }
            for (int i = 0; i < h; i++) {
                float d = hull[i].a;
                for (int j = 0; j < E; j++) d += 2 * y[j] * hull[i].x[j];
                gradient[i] = d;
            }
            int iterations = 0;
            for (; iterations < 60; iterations++) {
                int worst = 0, opt = 0;
                float a = 1e9, b = -1e9;
                for (int i = 0; i < h; i++) {
                    float c = gradient[i];
                    if (c < a) opt = i, a = c;
                    if (c > b && profit[i] > 1.e-7f) worst = i, b = c;
                }
                if (b - a < 1) break;
                float denom = gram[opt][opt] + gram[worst][worst] - 2 * gram[opt][worst];
                float step = min(profit[worst], (b - a) / max(1.f, denom));
                profit[worst] -= step;
                profit[opt] += step;
                for (int j = 0; j < E; j++) y[j] += step * (hull[opt].x[j] - hull[worst].x[j]);
                for (int i = 0; i < h; i++) gradient[i] += step * (gram[opt][i] - gram[worst][i]);
            }
            if (dup && iterations < 2) break;
        }
        if (use_symmetry) enforce();
        return makeprices(cost, bb);
    }
    int makeprices(int cost, B bb) {
        int low = S * cost + 15 * H;
        int* z = zcost[6];
        for (int i = 0; i < E; i++) low -= z[i] * z[i];
        for (int d = 0; d < 2; d++) {
            auto& p = P[d + 3];
            int f[1024] = {};
            for (int a = 1; a <= M; a++) {
                int h = 0;
                for (int j = 0; j < deg[a]; j++) h += z[edge[a][j]];
                f[a] = W[d][a] * (2 * h - deg[a] * W[d][a]);
            }
            int mn = 9999999;
            for (int i = 0; i < (int)p.o.size(); i++) {
                auto& a = p.o[i].parts;
                int price = S * unary[d][i] + f[a[0]] + f[a[1]] + f[a[2]] + f[a[3]];
                vals[d][i] = price;
                mn = min(mn, price);
            }
            low += mn * (d ? 1 : 6);
            minval[d] = mn;
        }
        // Halve with downward rounding (and saturate entries at 65535).
        // Since the budget must remain <65535, saturated values cannot fit.
        int bud = target * S - low;
        if (bud < 0) return -1;
        if (bud / 2 >= 65535) return -2;
        auto& tt = layers[6].t;
        int n = P[3].o.size();
        for (int i = 0; i < n; i++) tt[i] = D(min(65535, (vals[0][i] - minval[0]) / 2));
        fill(tt + n, tt + Nt, 65535);
        qlist.clear();
        for (int i = 0; i < (int)P[4].o.size(); i++) {
            int v = vals[1][i] - minval[1];
            if (v <= bud) qlist.push_back({i, v / 2});
        }
        qmin[6] = 0;
        return bud / 2;
    }
    bool qpossible(int n, int budget, int room) {
        auto& curr = n == 6 ? qlist : active[n];
        auto& next = active[n - 1];
        next.clear();
        int mn = 999999;
        auto d = rows[chosen[n]].q.data();
        for (auto& k : curr) {
            int p = k.p + d[k.id];
            if (p > budget) continue;
            if (n > 1) {
                mn = min(mn, p);
                next.push_back({k.id, p});
                continue;
            }
            int u = unary[1][k.id];
            auto m = P[4].o[k.id].edges;
            for (int j = 1; j <= 6; j++) u += loss(P[3].o[chosen[j]].edges, m);
            if (u <= room) return true;
        }
        qmin[n - 1] = mn;
        return !next.empty();
    }
    // At this node pick a cheapest remaining T, ties by shape id. A
    // completion has such a pivot priced <= prior/n. One of the other
    // T's then has current price <= prior/(n-1), justifying the shortlist
    // used to lower-bound the next minimum. Descendants retain the entire
    // allowed T table. Repeats of the selected pivot are allowed.
    bool dfs(int n, int b, int c) {
        ++tot;
        D *v = layers[n].t, *z = layers[n - 1].t;
        int count = 0;
        int* ids = layers[n].ids;
        int prior = b - qmin[n];
        int vcost = 0;
        for (int e = 0; e < 45; e++) vcost += penalty[n][640 + zcost[n][e]];
        prior -= vcost / 2;
        if (prior < 0) return true;
        auto l = splat(n == 1 ? prior : prior / (n - 1));
        for (int j = 0; j < Nt; j += 16) {
            Y x = get(v + j);
            unsigned options = _mm256_movemask_epi8(_mm256_cmpeq_epi16(x, _mm256_min_epu16(x, l))) & 0x55555555u;
            for (; options; options &= options - 1) {
                unsigned k = firstbit(options);
                ids[count++] = j + k / 2;
            }
        }
        l = splat(prior / n);
        for (int j = 0; j < Nt; j += 16) {
            Y x = get(v + j);
            unsigned options = _mm256_movemask_epi8(_mm256_cmpeq_epi16(x, _mm256_min_epu16(x, l))) & 0x55555555u;
            for (; options; options &= options - 1) {
                unsigned k = firstbit(options);
                k = j + k / 2;
                if (use_symmetry && !keep(n, k)) continue;
                int price = v[k], remain = b - price;
                int u = unary[0][k];
                auto a = P[3].o[k].edges;
                for (int i = n + 1; i <= 6; i++) u += loss(a, P[3].o[chosen[i]].edges) - 1;
                if (u > c) continue;

                chosen[n] = k;
                auto& r = rows[k];
                int* v0a = zcost[n - 1];
                memcpy(v0a, zcost[n], sizeof(zcost[n]));
                for (int l : P[3].o[k].parts)
                    for (int i = 0; i < deg[l]; i++) v0a[edge[l][i]] -= W[0][l];
                int sq = 0;
                for (int i = 0; i < 45; i++) sq += penalty[n - 1][640 + v0a[i]];
                sq /= 2;
                if (remain < sq) continue;
                if (n == 1) {
                    if (qpossible(n, remain - sq, c - u)) return false;
                    continue;
                }
                auto p = r.t.data();
                int mv = 65535;
                for (int i = 0; i < count; i++) {
                    int h = ids[i], a = v[h];
                    if (a < price + (h < k)) continue;
                    mv = min(mv, a + p[h]);
                }
                int left = remain - sq - (n - 1) * mv;
                if (left < qmin[n]) continue;
                if (!qpossible(n, left, c - u)) continue;
                if (n == 2) {
                    for (int i = 0; i < count; i++) {
                        int h = ids[i];
                        if (v[h] < price + (h < k)) continue;
                        if (use_symmetry && !keep(1, h)) continue;
                        int rest = remain - sq - v[h] - p[h];
                        if (rest < 0) continue;
                        int um = unary[0][h];
                        U g = P[3].o[h].edges;
                        for (int j = 2; j <= 6; j++) um += loss(g, P[3].o[chosen[j]].edges) - 1;
                        if (um > c - u) continue;
                        chosen[1] = h;
                        if (qpossible(1, rest, c - u - um)) return false;
                    }
                    continue;
                }
                Y mn = splat(65535), v0 = splat(price), v1 = splat(price + 1);
                for (int i = 0; i < Nt; i += 16) {
                    Y x = get(v + i), mask = i < j ? v1 : v0;
                    Y allow = _mm256_cmpeq_epi16(x, _mm256_max_epu16(mask, x));
                    Y y = _mm256_adds_epu16(x, get(p + i));
                    y = _mm256_or_si256(y, _mm256_xor_si256(allow, splat(65535)));
                    store(z + i, y);
                    mn = _mm256_min_epu16(mn, y);
                }

                for (int i = j; i < int(k); i++)
                    if (v[i] == price) z[i] = 65535;
                if (!dfs(n - 1, remain, c - u)) return false;
            }
        }
        return true;
    }
};

#ifndef _MSC_VER
#undef __popcnt
#undef __popcnt64
#endif
// The caller supplies its strictly feasible incumbent loss best (smaller
// is better). A true result excludes every loss <= best - 1.
template <class Sizes, class Clauses>
bool prove(int n, const Sizes& d, const Clauses& clauses, int best, int jobs = 1, bool trace = false) {
    if (n != N || d.size() != 12 || count(d.begin(), d.end(), 2) != 5 || count(d.begin(), d.end(), 3) != 6 ||
        count(d.begin(), d.end(), 4) != 1)
        return false;
    bool forced = false;
    for (auto& c : clauses)
        if (c.size() == 2 && c[0].first != c[1].first && d[c[0].first] == 2 && d[c[1].first] == 2 &&
            (c[0].second & 3) != 3 && (c[1].second & 3) != 3)
            forced = true;
    if (!forced) return false;
    // Only the shape is used below. Constant binary columns in the forbidden
    // pair can be refined by copying the opposite nonconstant partition, or
    // giving both the same nonconstant partition, preserving a missing pair.
    // Refinement cannot lower coverage, and all other restrictions are relaxed.

    lock_guard<mutex> hold(execution);
    int inevitable = 10 * (N - 4) + 30 * (N - 6) + 5 * (N - 8);
    if (best <= inevitable + 15) return true;
    if (best >= inevitable + 50) return false;
    target = best - 1 - inevitable;
    jobs = max(1, min(jobs, 64));
    startTime = chrono::steady_clock::now();

    call_once(initialized, [&] {
        setup();
        penalties();
        if (P[3].sz != Nt || P[4].sz != Nq) abort();
        vector<thread> v;
        atomic<int> next(0);
        for (int j = 0; j < jobs; j++)
            v.emplace_back([&] {
                for (int i = next++; i < int(rows.size()); i = next++) rows[i].make(i);
            });
        for (auto& t : v) t.join();
    });
    auto fronts = bin();
    shuffle(fronts.begin(), fronts.end(), mt19937(333));
    atomic<int> idx(0), searched(0), freebb(0), sym(0), done(0);
    atomic<bool> stop(false);
    atomic<long long> total(0);
    vector<thread> tasks;
    for (int j = 0; j < jobs; j++)
        tasks.emplace_back([&] {
            auto w = make_unique<Worker>();
            w->use_symmetry = true;
            for (int i = idx++; i < int(fronts.size()) && !stop; i = idx++) {
                B b = fronts[i];
                int cost = 0;
                for (int j = 0; j < 5; j++)
                    for (int h = 0; h < j; h++) {
                        int x = b[h], y = b[j];
                        cost += !(x & y) + !(x & ~y) + !(y & ~x) + !((x | y) ^ M);
                    }
                if (!cost) {
                    ++freebb;
                    continue;
                }
                if (cost + 6 * w->add(b, 0) + w->add(b, 1) + 15 > target) continue;
                if (!minimal(b)) {
                    ++sym;
                    continue;
                }
                ++done;
                int bud = w->fwprices(cost, b);
                if (bud == -1) continue;
                if (bud < 0 || !w->dfs(6, bud, target - cost - 15)) {
                    stop = true;
                    break;
                }
                total += w->tot;
                w->tot = 0;
                if (++searched % 1000 == 0 && trace)
                    fprintf(stderr, "agreement10 next=%d searched=%d nodes=%lld elapsed=%.3f\n", idx.load(),
                            searched.load(), total.load(), elapsed());
            }
        });
    for (auto& t : tasks) t.join();
    if (trace)
        fprintf(
            stderr,
            "agreement10 fronts=%zu no-missing=%d sym=%d priced=%d search=%d nodes=%lld certified=%d elapsed=%.3f\n",
            fronts.size(), freebb.load(), sym.load(), done.load(), searched.load(), total.load(), int(!stop),
            elapsed());
    return !stop;
}
}  // namespace agreement10

struct Model {
    // Agreement and dense projections can partition the search across workers.
    int jobs = 1;
    int n, k, ideal;
    bool wideFirst = false;
    Word d, order;
    vector<Clause> clauses;
    vector<Word> incident;
    vector<vector<Mask>> twins;
    vector<Word> interchangeable;
    vector<Shape> shapes;
    map<Word, int> byShape;
    int supportLB = 0;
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
        for (int run = 0; run < runs && best > supportLB; run++) {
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

    struct RowFactor {
        Word vars;
        vector<Word> alphabet;
    };
    void alphabet(RowFactor& f) {
        Word x(k, -1);
        auto rec = [&](auto&& self, int depth) -> void {
            if (depth == int(f.vars.size())) {
                Word v;
                for (int p : f.vars) v.push_back(x[p]);
                f.alphabet.push_back(v);
                if (f.alphabet.size() > 24) throw Limit();
                return;
            }
            int p = f.vars[depth];
            for (int i = 0; i < d[p]; i++) {
                x[p] = i;
                bool ok = true;
                for (int c : incident[p]) {
                    bool good = false;
                    for (auto [q, w] : clauses[c])
                        if (x[q] < 0 || (w & one(x[q]))) {
                            good = true;
                            break;
                        }
                    if (!good) {
                        ok = false;
                        break;
                    }
                }
                if (ok) self(self, depth + 1);
            }
            x[p] = -1;
        };
        rec(rec, 0);
        if (f.alphabet.empty()) throw Limit();
    }
    // Pair supports and a joint histogram for a small connected row model.
    int profileFloor() {
        if (k > 24 || *max_element(d.begin(), d.end()) > 12 || clauses.size() > 200) return 0;
        auto a = initial();
        if (!propagate(a)) return 0;
        vector<Word> cap(k, Word(k));
        int upper = 0;
        for (int p = 0; p < k; p++)
            for (int q = 0; q < p; q++) {
                int ok = 0;
                for (Mask v = a[p][0]; v && ok < n; v &= v - 1)
                    for (Mask w = a[q][0]; w && ok < n; w &= w - 1) {
                        auto b = a;
                        b[p][0] = one(bit(v));
                        b[q][0] = one(bit(w));
                        ok += propagate(b);
                    }
                cap[p][q] = cap[q][p] = ok;
                upper += ok;
            }
        int extra = 0;
        long long tried = 0;
        vector<bool> seen(k);
        for (int p = 0; p < k; p++)
            if (!seen[p]) {
                Word cols{p};
                seen[p] = true;
                for (int i = 0; i < int(cols.size()); i++)
                    for (int j : incident[cols[i]])
                        for (auto t : clauses[j])
                            if (!seen[t.first]) {
                                cols.push_back(t.first);
                                seen[t.first] = true;
                            }
                int h = int(cols.size());
                if (h < 2 || h > 6) continue;
                RowFactor f;
                f.vars = cols;
                try {
                    alphabet(f);
                } catch (Limit&) {
                    continue;
                }
                auto& legal = f.alphabet;
                int z = int(legal.size());
                if (z < 1 || z > 12) continue;
                long long size = 1;
                for (int i = 1; i <= n && size < 200000; i++) size = size * (z + i - 1) / i;
                if (size >= 200000) continue;
                int internal = 0;
                for (int i = 0; i < h; i++)
                    for (int j = 0; j < i; j++) internal += cap[cols[i]][cols[j]];
                Word outside;
                for (int q = 0; q < k; q++)
                    if (find(cols.begin(), cols.end(), q) == cols.end()) outside.push_back(q);
                int counts[6][12]{}, bestExtra = INF;
                Mask pairSeen[6][6][12]{};
                auto hist = [&](auto&& self, int lo, int left, int shortfall) -> void {
                    if (bestExtra <= extra) return;
                    if (!left) {
                        ++tried;
                        for (int i = 0; i < h; i++)
                            for (int q : outside) {
                                int t = cap[cols[i]][q];
                                for (int v = 0; v < d[cols[i]]; v++) t -= min(counts[i][v], d[q]);
                                shortfall += max(0, t);
                            }
                        bestExtra = min(bestExtra, shortfall);
                        return;
                    }
                    for (int j = lo; j < z; j++) {
                        auto& v = legal[j];
                        int add = 0;
                        Mask save[6][6];
                        for (int u = 0; u < h; u++) {
                            ++counts[u][v[u]];
                            for (int t = 0; t < u; t++) {
                                auto& y = pairSeen[u][t][v[u]];
                                save[u][t] = y;
                                if (!(y & one(v[t]))) ++add;
                                y |= one(v[t]);
                            }
                        }
                        self(self, j, left - 1, shortfall - add);
                        for (int u = 0; u < h; u++) {
                            --counts[u][v[u]];
                            for (int t = 0; t < u; t++) pairSeen[u][t][v[u]] = save[u][t];
                        }
                    }
                };
                hist(hist, 0, n, internal);
                // Use a maximum because the stars may share a crossing edge.
                extra = max(extra, bestExtra);
            }
        if (trace) cerr << "support " << upper << " component loss " << extra << " histograms " << tried << "\n";
        return ideal - upper + extra;
    }

    struct ComponentBound {
        Model& m;
        // One equality bit per row pair, packed by the later row.
        struct U {
            uint64_t low = 0;
            unsigned last = 0;
            void add(int i, int j) {
                if (i < 11)
                    low |= 1ULL << (i * (i - 1) / 2 + j);
                else
                    last |= 1U << j;
            }
            U operator&(const U& x) const { return {low & x.low, last & x.last}; }
            U& operator&=(const U& x) { return *this = *this & x; }
            explicit operator bool() const { return low || last; }
        };
        int n, k, room = 0;
        int cap[16][16]{};
        bool full[16]{};
        uint64_t hi = 0, lo = 0;
        U allPairs;
        struct Type {
            U pairset, inv;
            unsigned char reach[13]{}, part[12]{};
        };
        struct Item {
            U pairset, inv;
            int index, unary;
        };
        struct List {
            vector<Item> opts;
            int low;
        };
        Word block, ord;
        vector<Word> rows;
        vector<Type> types[13];
        vector<vector<List>> stage;
        vector<Type> anchor;
        long long loops = 0, nodes = 0, anchors = 0;
        Word sample, indices;
        ComponentBound(Model& owner) : m(owner), n(m.n), k(m.k) {}
        Type encode(const Word& w) {
            Type z;
            int a[31]{};
            copy_n(w.begin(), n, z.part);
            for (int i = 0; i < n; i++) {
                ++a[w[i]];
                for (int j = 0; j < i; j++) {
                    if (w[i] == w[j]) z.pairset.add(i, j);
                    if (w[i] < w[j]) z.inv.add(i, j);
                }
            }
            for (int d = 1; d <= n; d++)
                for (int b : a) z.reach[d] += min(d, b);
            return z;
        }
        int loss(U a, U b) const {
            uint64_t x = a.low & b.low, y = (((x & lo) + lo) | x) & hi;
            return int((a.last & b.last) != 0) + pop(Mask(y)) + pop(Mask(y >> 32));
        }
        int miss(U a, U b, int offset) const { return max(0, loss(a, b) - offset); }
        bool setup(const Domains& a) {
            if (n < 7 || n > 12 || k > 16 || m.best <= 0 || m.best == INF) return false;
            for (int p = 0; p < k; p++)
                for (int q = 0; q < k; q++) {
                    if (m.d[p] < 2 || m.d[p] > n) return false;
                    cap[p][q] = min(n, m.d[p] * m.d[q]);
                }
            for (int j = 1; j < n; j++) {
                if (j < 11) hi |= 1ULL << (j * (j + 1) / 2 - 1);
                for (int t = 0; t < j; t++) allPairs.add(j, t);
            }
            lo = allPairs.low ^ hi;
            Word id(k);
            iota(id.begin(), id.end(), 0);
            for (auto& C : m.clauses)
                for (auto u : C) {
                    int a = id[C[0].first], b = id[u.first];
                    if (a != b)
                        for (int& x : id)
                            if (x == b) x = a;
                }
            for (int r = 0; r < k; r++) {
                Word comp;
                for (int p = 0; p < k; p++)
                    if (id[p] == r) comp.push_back(p);
                if (comp.size() < 2) continue;
                int prod = 1;
                for (int p : comp) {
                    prod *= m.d[p];
                    if (prod > 512) break;
                }
                if (prod > 512) continue;
                Word v(k);
                vector<Word> legal;
                for (int t = 0; t < prod; t++) {
                    int num = t;
                    for (int p : comp) {
                        v[p] = num % m.d[p];
                        num /= m.d[p];
                    }
                    bool ok = true;
                    for (auto& C : m.clauses)
                        if (!C.empty() && id[C[0].first] == r) {
                            bool hit = false;
                            for (auto [p, z] : C)
                                if (z & one(v[p])) {
                                    hit = true;
                                    break;
                                }
                            if (!hit) {
                                ok = false;
                                break;
                            }
                        }
                    if (ok) legal.push_back(v);
                }
                if (legal.empty()) return false;
                for (int p : comp)
                    for (int q : comp)
                        if (p != q) {
                            set<pair<int, int>> xy;
                            for (auto& w : legal) xy.emplace(w[p], w[q]);
                            cap[p][q] = min(n, int(xy.size()));
                        }
                if (block.empty() || legal.size() < rows.size()) {
                    rows = legal;
                    block = comp;
                }
            }
            if (block.empty() || rows.size() > 8 || block.size() == k) return false;
            room = m.best - 1;
            for (int p = 0; p < k; p++) {
                for (int q = 0; q < p; q++) room -= n - cap[p][q];
                if (find(block.begin(), block.end(), p) == block.end()) ord.push_back(p);
            }
            if (room > 7) return false;
            if (room < 0) return true;
            // A missing value reduces capacity against each other column.
            for (int p : ord) {
                int lower = 0;
                for (int q = 0; q < k; q++)
                    if (p != q) lower += max(0, cap[p][q] - (m.d[p] - 1) * m.d[q]);
                full[p] = lower > room;
            }
            sort(ord.begin(), ord.end(), [&](int p, int q) {
                if (m.d[p] == m.d[q]) return !m.incident[p].empty() && m.incident[q].empty();
                return make_pair(abs(n - 2 * m.d[p]), -m.d[p]) < make_pair(abs(n - 2 * m.d[q]), -m.d[q]);
            });
            if (m.trace) {
                cerr << "component room " << room << " legal " << rows.size() << " vars ";
                for (int q : block) cerr << q << " ";
                cerr << " order ";
                for (int q : ord) cerr << q << " ";
                cerr << "\n";
            }
            for (int p : ord) {
                int d = m.d[p];
                if (!types[d].empty()) continue;
                Word w(n);
                auto gen = [&](auto&& self, int i, int b) -> void {
                    if (b + n - i < d) return;
                    if (i == n) {
                        auto t = encode(w);
                        bool ok = false;
                        for (int q : ord)
                            if (m.d[q] == d) {
                                int floor = 0;
                                for (int r = 0; r < k; r++)
                                    if (r != q) floor += max(0, cap[q][r] - t.reach[m.d[r]]);
                                if (floor <= room) {
                                    ok = true;
                                    break;
                                }
                            }
                        if (ok) {
                            if (types[d].size() >= 420000) throw Limit();
                            types[d].push_back(t);
                        }
                        return;
                    }
                    for (int z = 0; z < min(d, b + 1); z++) {
                        w[i] = z;
                        self(self, i + 1, max(b, z + 1));
                    }
                };
                gen(gen, 0, 0);
                if (m.trace) cerr << "rank " << d << " count " << types[d].size() << "\n";
            }
            stage.resize(k + 1, vector<List>(k));
            anchor.resize(k);
            indices.resize(k);
            sample.resize(n);
            return true;
        }

        // Each exact residual partition refines a possibly coarser
        // original assignment. Permit repeated labels, charging exactly
        // the increase in pair deficits each time two blocks merge.
        long long leaves = 0, assignments = 0;
        void resolve(int gap) {
            if (++leaves > 2000000) throw Limit();
            vector<Word> x(k);
            Word needLabels;
            U part[16];
            bool fixed[16]{};
            for (int p : block) {
                x[p].assign(anchor[p].part, anchor[p].part + n);
                part[p] = anchor[p].pairset;
                fixed[p] = true;
            }
            for (int p : ord) {
                auto& t = types[m.d[p]][indices[p]];
                part[p] = t.pairset;
                x[p].assign(t.part, t.part + n);
                if (!m.incident[p].empty()) needLabels.push_back(p);
            }
            sort(needLabels.begin(), needLabels.end(), [&](int p, int q) { return m.d[p] < m.d[q]; });
            auto label = [&](auto&& self, int i, int left) -> void {
                if (i == int(needLabels.size())) {
                    m.accept(x);
                    return;
                }
                int p = needLabels[i];
                auto& w = types[m.d[p]][indices[p]].part;
                Mask pool[13];
                fill(pool, pool + m.d[p], all(m.d[p]));
                // The last column of each clause enforces that clause.
                for (int c : m.incident[p]) {
                    Mask keep = 0;
                    bool ready = true;
                    for (auto [q, z] : m.clauses[c])
                        if (p == q)
                            keep = z;
                        else if (!fixed[q]) {
                            ready = false;
                            break;
                        }
                    if (!ready) continue;
                    for (int r = 0; r < n; r++) {
                        bool hit = false;
                        for (auto [q, z] : m.clauses[c])
                            if (q != p && (z & one(x[q][r]))) {
                                hit = true;
                                break;
                            }
                        if (!hit && !(pool[w[r]] &= keep)) return;
                    }
                }
                fixed[p] = true;
                auto next = [&](auto&& assign, int b, Mask used, int rem) -> void {
                    if (b == m.d[p]) {
                        self(self, i + 1, rem);
                        return;
                    }
                    for (Mask possible = pool[b]; possible; possible &= possible - 1) {
                        if (++assignments > 1000000000) throw Limit();
                        int val = bit(possible), v = rem;
                        if (!(used & one(val)) && (m.twins[p][val] & ~used)) continue;
                        for (int r = 0; r < n; r++)
                            if (w[r] == b) x[p][r] = val;
                        U before = part[p];
                        if (used & one(val)) {
                            if (full[p]) continue;
                            U now = before;
                            for (int r = 0; r < n; r++)
                                if (w[r] == b)
                                    for (int j = 0; j < n; j++)
                                        if (w[j] < b && x[p][j] == val) {
                                            int u = max(r, j);
                                            now.add(u, min(r, j));
                                        }
                            for (int q = 0; q < k; q++)
                                if (q != p) {
                                    int off = n - cap[p][q];
                                    v -= miss(now, part[q], off) - miss(before, part[q], off);
                                    if (v < 0) break;
                                }
                            if (v < 0) continue;
                            part[p] = now;
                        }
                        assign(assign, b + 1, used | one(val), v);
                        part[p] = before;
                    }
                };
                next(next, 0, 0, left);
                fixed[p] = false;
            };
            label(label, 0, gap);
        }

        void visit(int depth, int gap, int reserve, U ties) {
            ++nodes;
            if (depth == int(ord.size())) return resolve(gap);
            int p = ord[depth];
            auto& s = stage[depth];
            auto& t = stage[depth + 1];
            int others = reserve - s[p].low;
            int low = 0;
            if (depth && m.incident[p].empty()) {
                int q = ord[depth - 1];
                if (m.d[p] == m.d[q] && m.incident[q].empty()) low = indices[q];
            }
            set<array<uint64_t, 12>> signatures;
            for (auto u : s[p].opts) {
                if (u.index < low) continue;
                if (u.unary + others > gap || (u.inv & ties)) continue;
                if (!depth) {
                    // Equal block-by-anchor counts imply isomorphic
                    // partitions by permuting rows with equal anchors.
                    array<uint64_t, 12> sig{};
                    auto& w = types[m.d[p]][u.index].part;
                    for (int j = 0; j < n; j++) sig[w[j]] += 1ULL << (4 * sample[j]);
                    sort(sig.begin(), sig.end());
                    if (!signatures.insert(sig).second) continue;
                }
                int left = gap - u.unary, newsum = others;
                bool ok = true;
                U equal = ties & u.pairset;
                for (int i = int(ord.size()) - 1; i > depth; i--) {
                    int q = ord[i], lim = left - newsum + s[q].low, best = INF;
                    int off = n - cap[p][q];
                    auto& dst = t[q].opts;
                    dst.clear();
                    auto& src = s[q].opts;
                    loops += src.size();
                    if (loops > 50000000000LL) throw Limit();
                    bool exact = full[p] && full[q] && cap[p][q] < min(n, m.d[p] * m.d[q]);
                    for (auto x : src)
                        if (x.unary <= lim) {
                            int extra = loss(u.pairset, x.pairset) - off;
                            if (exact && extra < 0) continue;
                            x.unary += max(0, extra);
                            if (x.unary <= lim) {
                                best = min(best, x.unary);
                                dst.push_back(x);
                            }
                        }
                    if (best > lim) {
                        ok = false;
                        break;
                    }
                    t[q].low = best;
                    newsum += best - s[q].low;
                }
                indices[p] = u.index;
                if (ok) visit(depth + 1, left, newsum, equal);
            }
        }
        bool start() {
            int gap = room;
            U ties = allPairs;
            for (int p : block) {
                Word w;
                for (int i : sample) w.push_back(rows[i][p]);
                auto& u = anchor[p];
                u = encode(w);
                ties &= u.pairset;
                for (int q : block)
                    if (q < p) gap -= miss(u.pairset, anchor[q].pairset, n - cap[p][q]);
            }
            // Equivalent values may be ordered by decreasing frequency.
            for (int p : block) {
                int cnt[13]{};
                for (int i : sample) cnt[rows[i][p]]++;
                for (int j = 0; j < m.d[p]; ++j)
                    for (Mask z = m.twins[p][j]; z; z &= z - 1)
                        if (cnt[j] > cnt[bit(z)]) return true;
            }
            int coarse = 0, floors[16]{};
            for (int p : block)
                for (int q : ord) floors[q] += max(0, cap[p][q] - anchor[p].reach[m.d[q]]);
            for (int p : ord) coarse += floors[p];
            if (coarse > gap) return true;
            int sum = 0;
            for (int p : ord) {
                auto& s = stage[0][p];
                s.opts.clear();
                s.low = INF;
                auto& v = types[m.d[p]];
                for (int j = 0; j < int(v.size()); j++) {
                    auto& x = v[j];
                    int z = 0, lb = 0;
                    for (int q : block) z += miss(x.pairset, anchor[q].pairset, n - cap[p][q]);
                    if (z + coarse - floors[p] > gap) continue;
                    for (int q : ord)
                        if (q != p) lb += max(0, cap[p][q] - x.reach[m.d[q]]);
                    if (z + lb + coarse - floors[p] > gap) continue;
                    s.opts.push_back({x.pairset, x.inv, j, z});
                    s.low = min(s.low, z);
                }
                sum += s.low;
                if (sum > gap) return true;
            }
            ++anchors;
            visit(0, gap, sum, ties);
            return true;
        }
        bool enumerate(int r, int lo) {
            if (r == n) return start();
            for (int i = lo; i < int(rows.size()); i++) {
                sample[r] = i;
                if (!enumerate(r + 1, i)) return false;
            }
            return true;
        }
        bool run(const Domains& a) {
            try {
                if (!setup(a)) return false;
                bool ok = room < 0 || enumerate(0, 0);
                if (m.trace)
                    cerr << "components " << anchors << " nodes " << nodes << " scans " << loops << " leaves " << leaves
                         << " labels " << assignments << " time " << since(m.t0) << "\n";
                m.packNodes += nodes;
                m.liftNodes += assignments;
                if (ok) {
                    ++m.bounds;
                    ++m.cuts;
                }
                return ok;
            } catch (const Limit&) {
                m.packNodes += nodes;
                m.liftNodes += assignments;
                if (m.trace) cerr << "component limit " << loops << " scans " << leaves << " leaves\n";
                return false;
            } catch (const bad_alloc&) {
                return false;
            }
        }
    };

    // Two linked columns. Keep their joint frequencies, relax all other
    // clauses and charge the binary multiset at every search level.
    struct Near {
        Model& m;
        using U = uint64_t;
        int n, k, mask = 0, cut, copies = 0, P = -1, Q = -1, support = 0;
        long long calls = 0, moves = 0, compares = 0, anchors = 0, survive = 0, count[25]{};
        U lo = 0, hi = 0;
        struct T {
            U edges = 0;
            unsigned x = 0, y = 0;
        };
        struct State {
            T t, inv;
            array<int, 8> blocks{};
            int nblocks = 0, id = 0;
        };
        struct Entry {
            int id, loss;
        };
        vector<State> pool[9], assigned;
        Word order;
        vector<Word> pairs;
        vector<vector<vector<Entry>>> stage;
        vector<Word> low;
        explicit Near(Model& owner) : m(owner), n(m.n), k(m.k) {}
        int floor(int d, int r) const { return max(0, n - d * r); }
        int deficit(T a, T b) const {
            U x = a.edges & b.edges, z = (((x & lo) + lo) | x) & hi;
            return pop(Mask(z)) + pop(Mask(z >> 32)) + ((a.x & b.x) != 0) + ((a.y & b.y) != 0);
        }
        State encode(const Word& w, int d) {
            State s{};
            s.nblocks = d;
            for (int r = 0; r < n; r++) {
                int& b = s.blocks[w[r]];
                if (r < 11)
                    s.t.edges |= U(b) << (r * (r - 1) / 2);
                else if (r == 11)
                    s.t.x = b;
                else
                    s.t.y = b;
                b |= one(r);
                for (int j = 0; j < r; j++)
                    if (w[j] > w[r]) {
                        if (r < 11)
                            s.inv.edges |= 1ULL << (r * (r - 1) / 2 + j);
                        else if (r == 11)
                            s.inv.x |= one(j);
                        else
                            s.inv.y |= one(j);
                    }
            }
            return s;
        }
        int mincost(const State& t, int rank) const {
            int cost = min(n, t.nblocks * rank);
            for (int j = 0; j < t.nblocks; j++) cost -= min(rank, pop(t.blocks[j]));
            return cost;
        }
        void init(int d) {
            Word w(n);
            auto rec = [&](auto&& self, int r, int idx) -> void {
                if (idx + n - r < d) return;
                if (r == n) {
                    auto s = encode(w, d);
                    int c = copies * mincost(s, 2);
                    if (c > cut) return;
                    for (int l : order) c += mincost(s, l);
                    c -= mincost(s, d);
                    c += mincost(s, m.d[P]) + mincost(s, m.d[Q]);
                    if (c > cut) return;
                    s.id = int(pool[d].size());
                    pool[d].push_back(s);
                    if (pool[d].size() > 2500000) throw Limit();
                } else
                    for (int x = 0; x < min(d, idx + 1); x++) {
                        w[r] = x;
                        self(self, r + 1, max(idx, x + 1));
                    }
            };
            rec(rec, 0, 0);
            if (m.trace) cerr << "pool " << d << " size " << pool[d].size() << " time " << since(m.t0) << "\n";
        }
        bool setup() {
            if (n < 11 || n > 13 || k > 20 || m.best == INF) return false;
            mask = int(all(n));
            for (int p = 0; p < k; p++)
                if (m.d[p] < 2 || m.d[p] > 7) return false;
            for (int p = 0; p < k; p++)
                if (m.d[p] > 2)
                    for (int q = 0; q < p; q++)
                        if (m.d[q] > 2) {
                            vector<Word> uv;
                            for (int i = 0; i < m.d[p]; i++)
                                for (int j = 0; j < m.d[q]; j++) {
                                    bool ok = true;
                                    for (auto& C : m.clauses)
                                        if (C.size() == 2 && C[0].first == q && C[1].first == p)
                                            if (!(C[0].second & one(j)) && !(C[1].second & one(i))) {
                                                ok = false;
                                                break;
                                            }
                                    if (ok) uv.push_back({i, j});
                                }
                            if (uv.size() < m.d[p] * m.d[q] && uv.size() <= 10 && (P < 0 || uv.size() < pairs.size())) {
                                P = p;
                                Q = q;
                                pairs = uv;
                            }
                        }
            if (P < 0) return false;
            support = min(n, int(pairs.size()));
            cut = m.best - 1;
            for (int p = 0; p < k; p++) {
                for (int q = 0; q < p; q++) cut -= (p == P && q == Q ? n - support : floor(m.d[p], m.d[q]));
                if (p == P || p == Q) continue;
                if (m.d[p] == 2)
                    copies++;
                else
                    order.push_back(m.d[p]);
            }
            if (cut < 0) return true;
            if (cut > 8 || copies < 2 || order.empty() || order.size() > 6) return false;
            for (int r = 1; r < 11; r++) hi |= 1ULL << (r * (r + 1) / 2 - 1);
            lo = ((1ULL << 55) - 1) ^ hi;
            sort(order.begin(), order.end());
            if (n == 11) rotate(order.begin(), order.end() - 1, order.end());
            for (int d : order)
                if (pool[d].empty()) init(d);
            int width = int(order.size());
            stage.resize(width + 1, vector<vector<Entry>>(width));
            low.resize(width + 1, Word(width));
            assigned.resize(width + 2);
            credit.resize(width + 1);
            rates.resize(width);
            for (int i = 0; i < width; i++) rates[i].resize(pool[order[i]].size());
            return true;
        }
        set<Word> seen;
        // Used only after dropping all constraints except the two anchor
        // columns. Isomorphic *observed* tables induce the same subproblem.
        bool canonical(const Word& v) {
            int p = m.d[P], q = m.d[Q];
            int grid[8][8]{};
            for (int i : v) ++grid[pairs[i][0]][pairs[i][1]];
            if (p > q) {
                for (int i = 0; i < 8; i++)
                    for (int j = 0; j < i; j++) swap(grid[i][j], grid[j][i]);
                swap(p, q);
            }
            Word rows(p);
            iota(rows.begin(), rows.end(), 0);
            Word best;
            do {
                Word cols(q, 0);
                for (int r : rows)
                    for (int j = 0; j < q; j++) cols[j] = (cols[j] << 4) + grid[r][j];
                sort(cols.begin(), cols.end());
                if (best.empty() || cols < best) best = cols;
            } while (next_permutation(rows.begin(), rows.end()));
            return seen.insert(best).second;
        }
        void stats() {
            if (!m.trace) return;
            cerr << "anchors " << anchors << " survive " << survive << " nodes " << calls << " compares " << compares
                 << " binary " << moves << " levels ";
            for (int i = 0; i <= int(order.size()); i++) cerr << count[i] << " ";
            cerr << "time " << since(m.t0) << "\n";
        }
        int mono(const State& t, int b) const {
            int c = 0;
            for (int j = 0; j < t.nblocks; j++) {
                int w = t.blocks[j];
                c += int((w & b) != 0) + int((w & ~b) != 0);
            }
            return min(n, 2 * t.nblocks) - c;
        }
        T both(T a, T b) { return {a.edges & b.edges, a.x & b.x, a.y & b.y}; }
        bool bad(T t, T s) { return (t.edges & s.edges) || (t.x & s.x) || (t.y & s.y); }
        struct Binary {
            int id, cost;
        };
        vector<Binary> source;
        vector<vector<Binary>> filtered;
        vector<vector<vector<unsigned char>>> rates;
        vector<vector<Binary>> credit;
        long long memory = 0;
        // Each additional copy of a binary cut loses two against each
        // previous copy. Ignore losses between different cuts for this bound.
        int price(int p, const State& t, int left) {
            if (left < 0) return INF;
            auto &a = credit[p], &b = credit[p + 1];
            b.clear();
            auto& r = rates[p][t.id];
            int f[9]{};
            if (r.empty()) {
                int num = 1 << (n - 1);
                memory += num;
                if (memory > 570000000) throw Limit();
                r.resize(num);
                for (int x = 1; x < num; x++) r[x] = static_cast<unsigned char>(mono(t, x));
            }
            for (auto x : a)
                if (x.cost <= left) {
                    int c = x.cost + r[x.id];
                    if (c <= left) {
                        b.push_back({x.id, c});
                        ++f[c];
                    }
                }
            int h = copies, lb = 0;
            for (int i = 0; h && i <= left; i++) {
                int use = min(h, f[i]);
                h -= use;
                lb += use * i;
                if (i + 2 <= left) f[i + 2] += use;
            }
            return h ? INF : lb;
        }
        bool tail(int left) {
            ++moves;
            auto& lst = filtered.back();
            lst.clear();
            auto& item = assigned.back();
            auto& r = rates.back()[item.id];
            if (r.empty()) {
                int num = 1 << (n - 1);
                memory += num;
                if (memory > 570000000) throw Limit();
                r.resize(num);
                for (int x = 1; x < num; x++) r[x] = static_cast<unsigned char>(mono(item, x));
            }
            auto& cheap = credit[order.size() - 1];
            int best = INF;
            int freq[10] = {};
            for (auto e : cheap) {
                int s = e.cost + r[e.id];
                if (s <= left) {
                    best = min(best, s);
                    lst.push_back({e.id, s});
                    freq[s]++;
                }
            }
            if (best == INF || best * copies > left) return true;
            int remain = copies, debt = left;
            for (int i = 0; remain && i <= left; i++) {
                int t = min(freq[i], remain);
                remain -= t;
                debt -= t * i;
                if (i + 2 <= left) freq[i + 2] += t;
            }
            if (remain || debt < 0) return true;
            // Choose the cheapest current occurrence of a putative
            // completion and impose that lower key before charging its edges.
            auto dfs = [&](auto&& self, int h, int rem) -> bool {
                auto& v = filtered[h];
                for (int i = 0; i < int(v.size()); i++)
                    if (h * v[i].cost <= rem) {
                        if (h == 1) return false;
                        int avail = rem - v[i].cost;
                        auto& w = filtered[h - 1];
                        w.clear();
                        int a = v[i].id;
                        for (int j = 0; j < int(v.size()); j++)
                            if (v[j].cost > v[i].cost || (v[j].cost == v[i].cost && j >= i)) {
                                int b = v[j].id, c = v[j].cost + !(a & b) + !(a & ~b) + !(b & ~a);
                                if (c <= avail) w.push_back({b, c});
                            }
                        if (!self(self, h - 1, avail)) return false;
                    }
                return true;
            };
            return dfs(dfs, copies, left);
        }
        // Deleting non-perfect occurrences and extra copies leaves at
        // least copies - budget distinct zero-price cuts.
        struct Rate {
            U perfect;
            T t;
            int id;
        };
        vector<Rate> buckets[9];
        Word core;
        U perfect(const vector<unsigned char>& r) {
            if (core.size() > 64) return ~U(0);
            U z = 0;
            for (int i = 0; i < int(core.size()); i++) z |= U(!r[core[i]]) << i;
            return z;
        }
        int bits(U v) { return pop(Mask(v)) + pop(Mask(v >> 32)); }
        void index(int p, int left) {
            for (auto& b : buckets) b.clear();
            core.clear();
            for (auto e : credit[p])
                if (!e.cost) core.push_back(e.id);
            int D = order.back();
            for (auto y : stage[p].back()) {
                auto& item = pool[D][y.id];
                auto& r = rates.back()[y.id];
                if (r.empty()) {
                    int num = 1 << (n - 1);
                    memory += num;
                    if (memory > 570000000) throw Limit();
                    r.resize(num);
                    for (int x = 1; x < num; x++) r[x] = static_cast<unsigned char>(mono(item, x));
                }
                U z = perfect(r);
                if (y.loss + copies - bits(z) <= left) buckets[y.loss].push_back({z, item.t, y.id});
            }
        }
        bool visit(int p, int left, int reserve, T tie) {
            ++count[p];
            ++calls;

            int d = order[p], other = reserve - low[p][p];
            int unary = 0;
            for (int j = p + 1; j < int(order.size()); j++) unary += low[p][j];
            auto& v = stage[p];
            bool fast = n == 11 && p + 2 == int(order.size());
            if (fast) index(p, left - low[p][p]);
            for (auto& e : v[p]) {
                if (e.loss + other > left) continue;
                auto& z = pool[d][e.id];
                if (bad(tie, z.inv)) continue;
                assigned[p + 2] = z;
                int rest = left - e.loss;
                if (p + 1 == int(order.size())) {
                    ++count[p + 1];
                    if (!tail(rest)) return false;
                    continue;
                }
                int newsum = unary + price(p, z, rest - unary);
                if (newsum > rest) continue;
                if (fast) {
                    int D = order.back(), off = floor(d, D), limit = rest - newsum + unary;
                    U active = perfect(rates[p][e.id]);
                    T rem = both(tie, z.t);
                    for (int u = 0; u <= limit; u++) {
                        compares += buckets[u].size();
                        if (compares > 3000000000000LL) throw Limit();
                        for (auto& w : buckets[u]) {
                            int b = rest - u, owed = copies - bits(active & w.perfect);
                            if (owed > b) continue;
                            int pay = deficit(w.t, z.t) - off;
                            if (pay + u > limit || pay + owed > b) continue;
                            auto& item = pool[D][w.id];
                            if (bad(rem, item.inv)) continue;
                            assigned.back() = item;
                            if (!tail(b - pay)) return false;
                        }
                    }
                    continue;
                }
                bool ok = true;
                for (int j = p + 1; j < int(order.size()); j++) {
                    int cap = rest - newsum + low[p][j], mn = INF;
                    auto& out = stage[p + 1][j];
                    out.clear();
                    int D = order[j], off = floor(d, D);
                    compares += v[j].size();
                    if (compares > 3000000000000LL) throw Limit();
                    for (auto y : v[j])
                        if (y.loss <= cap) {
                            y.loss += deficit(z.t, pool[D][y.id].t) - off;
                            if (y.loss <= cap) {
                                out.push_back(y);
                                mn = min(mn, y.loss);
                            }
                        }
                    if (mn > cap) {
                        ok = false;
                        break;
                    }
                    low[p + 1][j] = mn;
                    newsum += mn - low[p][j];
                }
                if (ok && !visit(p + 1, rest, newsum, both(tie, z.t))) return false;
            }
            return true;
        }
        bool start(const Word& v) {
            Word p, q;
            int cost = support;
            for (int i = 0; i < n; i++) {
                p.push_back(pairs[v[i]][0]);
                q.push_back(pairs[v[i]][1]);
                cost -= !i || v[i] != v[i - 1];
            }
            if (cost > cut) return true;
            auto& a = assigned[0];
            auto& b = assigned[1];
            a = encode(p, m.d[P]);
            b = encode(q, m.d[Q]);
            int left = cut - cost;
            int paid = copies * (mincost(a, 2) + mincost(b, 2));
            Word base;
            int total = paid;
            for (int d : order) {
                base.push_back(mincost(a, d) + mincost(b, d));
                total += base.back();
            }
            if (total > left || !canonical(v)) return true;
            ++anchors;

            for (int j = 0; j < int(order.size()); j++) {
                auto& v0 = stage[0][j];
                v0.clear();
                int d = order[j], limit = left - total + base[j], mn = INF;
                int off = floor(d, m.d[P]) + floor(d, m.d[Q]);
                for (auto& e : pool[d]) {
                    int delta = deficit(a.t, e.t) + deficit(b.t, e.t) - off;
                    if (delta > limit) continue;
                    int pay = copies * mincost(e, 2);
                    for (int l = 0; l < int(order.size()); l++)
                        if (l != j) pay += mincost(e, order[l]);
                    if (delta + pay > limit) continue;
                    mn = min(mn, delta);
                    v0.push_back({e.id, delta});
                }
                if (mn > limit) return true;
                total += mn - base[j];
                low[0][j] = mn;
            }
            ++survive;
            source.clear();
            filtered.resize(copies + 1);
            for (int x = 1; x <= mask / 2; x++) {
                int v = mono(a, x) + mono(b, x);
                if (v + total - paid <= left) source.push_back({x, v});
            }

            credit[0] = source;
            return visit(0, left, total, both(a.t, b.t));
        }
        bool run() {
            try {
                if (!setup()) return false;
                if (cut < 0) return true;
                Word v(n);
                auto enumerate = [&](auto&& self, int i, int lo) -> bool {
                    if (i == n) return start(v);
                    for (int j = lo; j < int(pairs.size()); j++) {
                        v[i] = j;
                        if (!self(self, i + 1, j)) return false;
                    }
                    return true;
                };
                bool ok = enumerate(enumerate, 0, 0);
                stats();
                m.packNodes += moves + calls;
                ++m.bounds;
                m.cuts += ok;
                return ok;
            } catch (Limit&) {
                stats();
                return false;
            } catch (const bad_alloc&) {
                return false;
            }
        }
    };

    struct MixedTen {
        using U = uint64_t;
        using Byte = unsigned char;
        using V = __m256i;
        Model& m;
        explicit MixedTen(Model& source) : m(source) {}
        struct Wide {
            U pairs;
            int single;
            int set[4];
        };
        using Row = array<Byte, 512>;
        struct Class {
            int rows = 0, rank = 0;
            bool operator==(const Class& other) const { return rows == other.rows && rank == other.rank; }
        };
        struct Entry {
            U pairs;
            int i, v, price = 0;
        };
        struct Bits {
            U b[8]{};
        };
        vector<Bits> zero, oneMiss;
        static int overlap(const Bits& a, const Bits& b) {
            int sum = 0;
            for (int i = 0; i < 8; i++) {
#ifdef _MSC_VER
                sum += int(__popcnt64(a.b[i] & b.b[i]));
#else
                sum += __builtin_popcountll(a.b[i] & b.b[i]);
#endif
            }
            return sum;
        }
        struct Pool {
            Class c;
            int count = 0;
            Word cols;
            vector<int> options;
            int reserve = 0;
            int start = 0, stop = 0;
        };

        int p = -1, q = -1, xp, xq, b = 0, w = 0, limit = 0;
        vector<Wide> fam;
        vector<Row> S;
        vector<Pool> binary, large;
        int full = 1023, tail = 0;
        U hi = 0, lo = 0;
        Row bb[512]{};
        long long nodes[10]{}, moved = 0, projected = 0, leaves = 0, visits = 0;
        int qq(U a, U c) const {
            auto x = a & c;
            U mask = ((x & lo) + lo) | x;
            mask &= hi;
            return pop(Mask(mask)) + pop(Mask(mask >> 32));
        }
        int bx(int h, int t) const {
            return int((h & t) == 0) + int((h & (full ^ t)) == 0) + int((t & (full ^ h)) == 0) +
                   int((full & ~(h | t)) == 0);
        }
        int qx(int h, const Wide& z) const {
            int u = 0;
            for (int t : z.set) u += !(h & t) || !(t & ~h);
            return u;
        }
        void prepare(const Domains& base) {
            need(m.n == 10);
            for (int d : m.d) {
                if (d == 2)
                    b++;
                else if (d == 4)
                    w++;
                else
                    throw Limit();
            }
            need(b <= 16 && b >= 4 && w >= 1 && w <= 7);
            b -= 2;
            int top = 0;
            for (int j = 0; j < m.k; j++)
                if (m.d[j] == 2)
                    for (int l = 0; l < j; l++)
                        if (m.d[l] == 2)
                            for (int r = 0; r < 4; r++) {
                                auto a = base, c = base;
                                a[l][0] &= one(r & 1);
                                c[j][0] &= one(r >> 1);
                                if (!a[l][0] || !c[j][0] || !m.propagate(a) || !m.propagate(c)) continue;
                                int both = 0, either = 0;
                                for (int t = 0; t < m.k; t++)
                                    if (m.d[t] > 2) {
                                        both += pop(a[t][0]) == 1 && a[t][0] == c[t][0];
                                        either += a[t][0] != base[t][0] || c[t][0] != base[t][0];
                                    }
                                if (both && both * 100 + either > top) {
                                    top = both * 100 + either;
                                    p = l;
                                    q = j;
                                    xp = r & 1;
                                    xq = r >> 1;
                                }
                            }
            if (p < 0) throw Limit();
            for (int h = 1; h < 10; h++) hi |= U(1) << (h * (h + 1) / 2 - 1);
            lo = ((U(1) << 45) - 1) ^ hi;
            for (int i = 1; i < 512; i++)
                for (int j = 1; j < 512; j++) bb[i][j] = Byte(bx(i, j));
            Wide cur{};
            auto gen = [&](auto&& self, int r, int k, U pairs) -> void {
                if (k + 10 - r < 4) return;
                if (r == 10) {
                    cur.pairs = pairs;
                    cur.single = 0;
                    for (int x : cur.set) cur.single += pop(x) == 1;
                    fam.push_back(cur);
                    return;
                }
                for (int j = 0; j < min(k + 1, 4); j++) {
                    U v = U(cur.set[j]) << (r * (r - 1) / 2);
                    cur.set[j] ^= 1 << r;
                    self(self, r + 1, max(j + 1, k), pairs | v);
                    cur.set[j] ^= 1 << r;
                }
            };
            gen(gen, 0, 0, 0);
            need(fam.size() == 34105);
            S.resize(fam.size());
            zero.resize(fam.size());
            oneMiss.resize(fam.size());
            for (int i = 0; i < int(fam.size()); i++)
                for (int j = 1; j < 512; j++) {
                    S[i][j] = Byte(qx(j, fam[i]) - fam[i].single);
                    if (!S[i][j]) zero[i].b[j / 64] |= U(1) << (j % 64);
                    if (S[i][j] == 1) oneMiss[i].b[j / 64] |= U(1) << (j % 64);
                }
        }

        // On the affected rows a binary or quaternary column sees one common
        // reduced domain. Its blocks may touch at most that many labels there.
        // Other domain patterns are relaxed to full domains.
        void group(const Domains& a, int h) {
            int d = m.d[h], seen = 0, mask = 0;
            for (int r = 0; r < 10; r++)
                if (a[h][r] != all(d)) {
                    if (seen && seen != int(a[h][r])) {
                        mask = 0;
                        break;
                    }
                    seen = a[h][r];
                    mask |= 1 << r;
                }
            if (pop(mask) <= pop(seen) || 10 - pop(mask) + pop(seen) < d) mask = 0;
            Class c{mask, mask ? pop(seen) : d};
            auto& vec = d == 2 ? binary : large;
            for (auto& g : vec)
                if (g.c == c) {
                    g.count++;
                    g.cols.push_back(h);
                    return;
                }
            Pool g{};
            g.c = c;
            g.count = 1;
            g.cols.push_back(h);
            if (d == 2) {
                for (int i = 1; i < 512; i++)
                    if (!(i & mask) || !(mask & ~i)) g.options.push_back(i);
            } else {
                for (int i = 0; i < int(fam.size()); i++) {
                    int touch = 0;
                    for (int u : fam[i].set) touch += (u & mask) != 0;
                    if (touch <= c.rank) g.options.push_back(i);
                }
            }
            vec.push_back(std::move(g));
        }
        static V get(const Byte* a) { return _mm256_loadu_si256((const V*)a); }
        static void put(Byte* a, V v) { _mm256_storeu_si256((V*)a, v); }
        static V splat(int x) { return _mm256_set1_epi8(char(x)); }
        static int low(V v) { return Model::Relax::minbyte(v); }
        static int shortage(V v) { return Model::Relax::sumshort(v); }

        // The r-th extra copy of a candidate costs its unary plus 2*r.
        // Threshold L certifies h*L minus all positive shortfalls.
        int marginal(const Byte* a, int h, int reserve) {
            V mn = get(a);
            for (int i = 32; i < 512; i += 32) mn = _mm256_min_epu8(mn, get(a + i));
            int u = low(mn);
            if (u >= 240) return 250;
            int gain = 0;
            for (int d = 1; d <= 5; d++) {
                int v = d * h;
                for (int i = 0; i < 512 && v > gain; i += 32) {
                    V z = get(a + i);
                    for (int k = d; k >= 1; k -= 2) v -= shortage(_mm256_subs_epu8(splat(u + k), z));
                }
                if (v <= gain) break;
                gain = v;
            }
            return h * u + max(gain, reserve);
        }
        vector<Row> prefix[10];
        int estimate(int depth, int cap) {
            int v = 0;
            for (int g = 0; g < int(binary.size()); g++) {
                v += marginal(prefix[depth][g].data(), binary[g].count, binary[g].reserve);
                if (v > cap) break;
            }
            return v;
        }
        int append(int depth, int qidx, int mult, int cap) {
            int v = 0;
            for (int g = 0; g < int(binary.size()); g++) {
                auto src = prefix[depth][g].data();
                auto dst = prefix[depth + 1][g].data();
                for (int j = 0; j < 512; j += 32) {
                    V y = get(S[qidx].data() + j), z = y;
                    for (int h = 1; h < mult; h++) z = _mm256_add_epi8(z, y);
                    put(dst + j, _mm256_adds_epu8(get(src + j), z));
                }
                v += marginal(dst, binary[g].count, binary[g].reserve);
                if (v > cap) break;
            }
            return v;
        }
        struct BOption {
            int id, u, d;
        };
        struct BState {
            vector<vector<BOption>> groups;
        };
        BState last[18];
        bool binaryTail(int depth, int g, int h, int left, int owed = 0) {
            ++visits;
            if (g == int(binary.size())) return false;
            auto& src = last[depth].groups;
            int lb = 0, tail = 0;
            for (int a = g; a < int(binary.size()); a++) {
                int u = INF;
                for (auto& z : src[a]) u = min(u, z.u);
                if (u == INF) return true;
                int t = a == g ? h : binary[a].count;
                int gain = 0;
                for (int d = 1; d <= 6; d++) {
                    int cur = d * t;
                    for (auto z : src[a])
                        if (z.u < u + d) {
                            int y = u + d - z.u;
                            cur -= (y + 1) * (y + 1) / 4;
                            if (cur <= gain) break;
                        }
                    if (cur <= gain) break;
                    gain = cur;
                }
                int obj = u * t + max(gain, a == g ? 0 : binary[a].reserve);
                lb += obj;
                if (lb > left) return true;
                if (a > g) tail += obj;
            }
            for (auto p : src[g]) {
                if (h * p.u + tail > left) continue;
                auto& dst = last[depth + 1].groups;
                int next = h > 1 ? g : g + 1;
                int need = max(0, owed - p.d), remain = left - p.u - (h == 1 ? need : 0);
                if (remain < tail) continue;
                for (int a = next; a < int(binary.size()); a++) {
                    dst[a].clear();
                    for (auto q : src[a]) {
                        if (a == g && (q.u < p.u || (q.u == p.u && q.id < p.id))) continue;
                        int delta = bb[p.id][q.id];
                        q.u += delta;
                        if (a == g) q.d += delta;
                        if (q.u <= remain) dst[a].push_back(q);
                    }
                }
                if (!binaryTail(depth + 1, next,
                                next == g                   ? h - 1
                                : next < int(binary.size()) ? binary[next].count
                                                            : 0,
                                remain,
                                next == g                   ? need
                                : next < int(binary.size()) ? binary[next].reserve
                                                            : 0))
                    return false;
            }
            return true;
        }
        bool finish(int left) {
            ++leaves;
            for (int a = 0; a < int(binary.size()); a++) {
                auto& v = last[0].groups[a];
                v.clear();
                for (int i : binary[a].options)
                    if (prefix[w][a][i] <= left) v.push_back({i, prefix[w][a][i]});
            }
            return binaryTail(0, 0, binary[0].count, left, binary[0].reserve);
        }
        struct Node {
            vector<vector<Entry>> pools;
            Word minCost;
            U tie = 0;
        };
        Node tree[10];
        U initialTie(int a, int b) const {
            U v = 0;
            for (int r = 1; r < 10; r++)
                for (int s = 0; s < r; s++)
                    if (!(((a >> r) ^ (a >> s)) & 1) && !(((b >> r) ^ (b >> s)) & 1))
                        v |= U(1) << (r * (r - 1) / 2 + s);
            return v;
        }
        vector<U> inv;
        int anchorColor[10]{};
        int firstChoice = -1;
        // Preserve the two labelled anchors, the first selected partition
        // (if any), and reorder rows freely inside cells of that refinement.
        bool earlier(int depth, int candidate) {
            if (depth > 1) return false;
            int color[10]{}, label[10]{}, count[16][4]{}, size[16]{};
            for (int i = 0; i < 10; i++) {
                int old = 0;
                if (depth)
                    while (!(fam[firstChoice].set[old] & (1 << i))) ++old;
                int t = color[i] = anchorColor[i] * 4 + old;
                while (!(fam[candidate].set[label[i]] & (1 << i))) ++label[i];
                ++count[t][label[i]];
                ++size[t];
            }
            int src[4] = {0, 1, 2, 3};
            do {
                bool ok = true;
                for (int t = 0; t < 16; t++)
                    if (size[t] != size[(t & 12) + src[t & 3]]) {
                        ok = false;
                        break;
                    }
                if (!ok) continue;
                int rank[4] = {0, 1, 2, 3};
                do {
                    int passed[16]{};
                    for (int i = 0; i < 10; i++) {
                        int c = color[i], h = passed[c]++, k = 0;
                        auto* cnt = count[(c & 12) + src[c & 3]];
                        while (h >= cnt[rank[k]]) h -= cnt[rank[k++]];
                        if (k < label[i]) return true;
                        if (k > label[i]) break;
                    }
                } while (next_permutation(rank, rank + 4));
            } while (depth && next_permutation(src, src + 4));
            return false;
        }
        bool search(int depth, int a, int h, int left, int tailcost) {
            ++nodes[depth];
            if (moved + projected > 8000000000LL) throw Limit();
            auto& z = tree[depth];
            auto& child = tree[depth + 1];
            int tail = 0;
            for (int g = a + 1; g < int(large.size()); g++) tail += large[g].count * z.minCost[g];
            int candidate = (left - tail - tailcost) / h;
            if (candidate < z.minCost[a]) return true;

            // For h identical remaining slots and a candidate c, charge the
            // whole binary objective plus h copies of the c-binary interaction.
            // Sum these prices over selected slots and divide by h. This pays
            // the binary objective exactly once. The histogram uses only a few
            // cheapest levels and lower-bounds each price independently.
            bool price = h >= 2 && depth > 0;
            if (price) {
                struct Rate {
                    int mn, qty, duty;
                    Bits bit[4];
                } rate[18]{};
                int total = 0;
                for (int g = 0; g < int(binary.size()); g++) {
                    auto& t = rate[g];
                    auto f = prefix[depth][g].data();
                    V mn = splat(255);
                    for (int i = 0; i < 512; i += 32) mn = _mm256_min_epu8(mn, get(f + i));
                    t.mn = low(mn);
                    t.qty = binary[g].count;
                    t.duty = binary[g].reserve;
                    total += t.mn * t.qty;
                    for (int j = 0; j < 4; j++)
                        for (int i = 0; i < 512; i += 32)
                            t.bit[j].b[i / 64] |=
                                U(unsigned(_mm256_movemask_epi8(_mm256_cmpeq_epi8(get(f + i), splat(t.mn + j)))))
                                << (i % 64);
                }
                int room = left - tail - (h - 1) * z.minCost[a], used = 0, small = INF, prmin = INF;
                for (auto v : z.pools[a]) {
                    if (v.v + tailcost > room) continue;
                    ++projected;
                    int mu = total;
                    for (int g = 0; g < int(binary.size()); g++) {
                        auto& t = rate[g];
                        auto& ok = zero[v.i];
                        int m = t.qty, ac = overlap(t.bit[0], ok), benefit = max(t.duty, m - ac);
                        if (ac < m) {
                            int bc = overlap(t.bit[1], ok);
                            benefit = max(benefit, 2 * m - 2 * ac - bc);
                            if (ac + bc < m) {
                                int cc = overlap(t.bit[2], ok) + (h == 2 ? overlap(t.bit[0], oneMiss[v.i]) : 0);
                                benefit = max(benefit, 3 * m - 4 * ac - 2 * bc - cc);
                                if (2 * ac + bc + cc < m) {
                                    int dc = overlap(t.bit[3], ok) + (h <= 3 ? overlap(t.bit[3 - h], oneMiss[v.i]) : 0);
                                    benefit = max(benefit, 4 * m - 6 * ac - 4 * bc - 2 * cc - dc);
                                }
                            }
                        }
                        mu += benefit;
                    }
                    v.price = h * v.v + max(mu, tailcost);
                    prmin = min(prmin, v.price);
                    small = min(small, v.v);
                    z.pools[a][used++] = v;
                }
                if (small > candidate || prmin > left - tail) return true;
                z.pools[a].resize(used);
                z.minCost[a] = small;
            }
            for (auto p : z.pools[a]) {
                if ((price ? p.price > left - tail : p.v > candidate) || (z.tie & inv[p.i])) continue;
                if (earlier(depth, p.i)) continue;
                if (!depth) firstChoice = p.i;
                ++moved;
                int room = left - p.v, ub = room - tail - (h - 1) * (price ? z.minCost[a] : p.v);
                int lb = append(depth, p.i, 1, ub);
                if (lb > ub) continue;
                if (depth + 1 == w) {
                    if (!finish(room)) return false;
                    continue;
                }
                int next = h > 1 ? a : a + 1;
                bool valid = true;
                int used = lb;
                for (int g = next; g < int(large.size()); g++) {
                    int cnt = g == a ? h - 1 : large[g].count;
                    auto& out = child.pools[g];
                    out.clear();
                    int rest = 0;
                    for (int k = g + 1; k < int(large.size()); k++) rest += large[k].count * z.minCost[k];
                    int bound = room - used - rest - (cnt - 1) * (g == a && !price ? p.v : z.minCost[g]);
                    int low = INF;
                    for (auto x : z.pools[g]) {
                        if (x.v > bound) continue;
                        if (g == a && make_pair(price ? x.price : x.v, x.i) < make_pair(price ? p.price : p.v, p.i))
                            continue;
                        int c = qq(p.pairs, x.pairs);
                        if (price && g == a && x.price + h * c > h * (left - tail) - (h - 1) * p.price) continue;
                        x.v += c;
                        if (x.v <= bound) {
                            low = min(low, x.v);
                            out.push_back(x);
                        }
                    }
                    if (low == INF || (used += cnt * low) > room - rest) {
                        valid = false;
                        break;
                    }
                    child.minCost[g] = low;
                }
                child.tie = z.tie & p.pairs;
                if (valid && !search(depth + 1, next, h > 1 ? h - 1 : large[next].count, room, lb)) return false;
            }
            return true;
        }
        bool slice(const Domains& base, int t, int i, int j) {
            fill(nodes, nodes + 10, 0);
            moved = projected = leaves = visits = 0;
            auto a = base;
            int P = 0, Q = 0;
            for (int r = 0; r < 10; r++) {
                int u = r < t ? xp : 1 - xp, v = (r < t ? r < i : r < t + j) ? xq : 1 - xq;
                P |= u << r;
                Q |= v << r;
                anchorColor[r] = u * 2 + v;
                a[p][r] &= one(u);
                a[q][r] &= one(v);
                if (!a[p][r] || !a[q][r]) return true;
            }
            if (!m.propagate(a)) return true;
            // A forced monochromatic row set M covers at most d_other distinct
            // partners inside M. Each other row contributes at most one more.
            int upper = 0;
            Word force(m.k);
            for (int h = 0; h < m.k; h++)
                for (int v = 0; v < m.d[h]; v++) force[h] = max(force[h], int(count(a[h].begin(), a[h].end(), one(v))));
            for (int h = 0; h < m.k; h++)
                for (int u = 0; u < h; u++) {
                    int cap = min(10, m.d[h] * m.d[u]);
                    cap = min(cap, 10 - force[h] + m.d[u]);
                    cap = min(cap, 10 - force[u] + m.d[h]);
                    upper += cap;
                }
            if (upper <= m.ideal - m.best) return true;
            binary.clear();
            large.clear();
            for (int h = 0; h < m.k; h++)
                if (h != p && h != q) group(a, h);
            auto comp = [](const Pool& a, const Pool& b) { return a.options.size() < b.options.size(); };
            sort(binary.begin(), binary.end(), comp);
            sort(large.begin(), large.end(), comp);
            for (auto& c : binary) {
                for (auto& C : m.clauses)
                    if (C.size() == 2) {
                        if (find(c.cols.begin(), c.cols.end(), C[0].first) == c.cols.end()) continue;
                        if (find(c.cols.begin(), c.cols.end(), C[1].first) == c.cols.end()) continue;
                        c.reserve = max(c.reserve, (2 - pop(C[0].second)) * (2 - pop(C[1].second)));
                    }
            }
            for (auto& node : tree) {
                node.pools.resize(large.size());
                node.minCost.resize(large.size());
            }
            for (auto& v : prefix) v.resize(binary.size());
            for (auto& v : last) v.groups.resize(binary.size());
            for (int g = 0; g < int(binary.size()); g++) {
                auto& z = prefix[0][g];
                z.fill(255);
                for (int h : binary[g].options) z[h] = Byte(bx(P, h) + bx(Q, h));
            }

            // An inversion between two rows with identical prefixes would
            // allow a lexicographically smaller canonical partition.
            if (inv.empty())
                for (auto& z : fam) {
                    int label[10]{};
                    for (int j = 0; j < 4; j++)
                        for (int r = 0; r < 10; r++)
                            if (z.set[j] & (1 << r)) label[r] = j;
                    U v = 0;
                    for (int r = 1; r < 10; r++)
                        for (int s = 0; s < r; s++)
                            if (label[s] > label[r]) v |= U(1) << (r * (r - 1) / 2 + s);
                    inv.push_back(v);
                }
            int left = m.best - 1 - 6 * (b + 2) * (b + 1) / 2 - 2 * (b + 2) * w - bx(P, Q);
            auto& z = tree[0];
            z.tie = initialTie(P, Q);
            int total = 0;
            for (int g = 0; g < int(large.size()); g++) {
                int low = INF;
                auto& v = z.pools[g];
                v.clear();
                for (int u : large[g].options) {
                    auto& y = fam[u];
                    int price = qx(P, y) + qx(Q, y) + b * y.single;
                    low = min(low, price);
                    v.push_back({y.pairs, u, price});
                }
                z.minCost[g] = low;
                total += low * large[g].count;
            }
            int h = estimate(0, left);
            return total + h > left || search(0, 0, large[0].count, left, h);
        }
    };

    bool tenBinaryBound(const Domains& base) {
        if (plain || noSplit || n != 10 || best == INF || best == 0) return false;
        int b = int(count(d.begin(), d.end(), 2)), w = int(count(d.begin(), d.end(), 4));
        if (b < 8 || b > 16 || w == 0 || w > 7 || b + w != k) return false;
        try {
            MixedTen z(*this);
            z.prepare(base);
            for (int t = 0; t <= n; t++)
                for (int i = 0; i <= t; i++)
                    for (int j = 0; j <= n - t; j++) {
                        bool proved = z.slice(base, t, i, j);
                        long long seen = z.visits;
                        for (int l = 0; l <= z.w; l++) seen += z.nodes[l];
                        packNodes += seen;
                        ++bounds;
                        if (trace)
                            cerr << "binary counts " << t << " " << i << " " << j << " priced " << z.projected
                                 << " states " << seen << " proved " << proved << " time " << since(t0) << "\n";
                        if (!proved) return false;
                        ++cuts;
                    }
            return true;
        } catch (Limit&) {
            return false;
        }
    }

    // Select one large column and a family of columns with common
    // alphabet size. Outside pairs keep their elementary upper bounds.
    template <int D>
    struct UniformProjection {
        Model& m;
        int n, h = 0, q = 0, anchor = 0, upper = 0;
        Word equal, outside;
        int caps[16][16]{}, sizes[16]{};
        Mask Q[16]{};
        long long effort = 0, visits = 0, lifts = 0, profiles = 0, binaryVisits = 0;
        struct Shape {
            array<Mask, D> part{};
            int unary = 0;
        };
        struct Option {
            int id, cost;
        };
        vector<Shape> types;
        vector<Option> pool[17];
        int ids[16]{};
        UniformProjection(Model& owner) : m(owner), n(owner.n) {}
        int limit = INF;
        int target() const { return min(limit, upper - (m.ideal - m.best) - 1); }
        // All intersections are counted once. Any omitted labels can
        // first be restored by refinement in this relaxation.
        static int absent(Mask x, const Shape& b) {
            int v = 0;
            for (Mask y : b.part) v += !(x & y);
            return v;
        }
        static int miss(const Shape& a, const Shape& b) {
            int v = 0;
            for (Mask x : a.part) v += absent(x, b);
            return v;
        }
        bool setup() {
            if (n < 8 || n > 14 || m.k > 16 || m.best <= 0 || m.best == INF) return false;
            anchor = int(max_element(m.d.begin(), m.d.end()) - m.d.begin());
            q = m.d[anchor];
            if (q <= D || q > n || D * D > n) return false;
            for (int j = 0; j < m.k; j++)
                if (j != anchor) (m.d[j] == D ? equal : outside).push_back(j);
            h = int(equal.size());
            if (h < 4) return false;
            for (int j = 0; j < m.k; j++)
                for (int i = 0; i < j; i++) {
                    int cap = min(n, m.d[i] * m.d[j]);
                    if ((i == anchor || m.d[i] == D) && (j == anchor || m.d[j] == D))
                        cap = m.d[i] * m.d[j];
                    else
                        for (auto& C : m.clauses)
                            if (C.size() == 2 && C[0].first == i && C[1].first == j) {
                                int a = m.d[i], b = m.d[j];
                                cap = min(cap, a * b - (a - pop(C[0].second)) * (b - pop(C[1].second)));
                            }
                    caps[i][j] = caps[j][i] = cap;
                    upper += cap;
                }
            return target() <= max(9, h * max(0, D * q - n) + 16);
        }
        // Label a projected optimum if possible. This is only a heuristic:
        // any missed or failed lift causes fallback, never a cut.
        bool lift() {
            if (!m.incident[anchor].empty()) return false;
            for (int p : outside)
                if (m.d[p] != 2) return false;
            vector<Word> x(m.k, Word(n));
            bool fixed[16]{};
            for (int j = 0; j < q; j++)
                for (Mask u = Q[j]; u; u &= u - 1) x[anchor][bit(u)] = j;
            fixed[anchor] = true;
            // Binary cuts meeting every block of each chosen partition.
            Word cuts;
            for (Mask a = 1; a < one(n - 1); a++) {
                bool ok = true;
                for (int j = 0; j < q && ok; j++) ok = (a & Q[j]) && (~a & Q[j]);
                for (int j = 0; j < h && ok; j++) {
                    auto& t = types[ids[j]];
                    ok = !absent(a, t) && !absent(~a, t);
                }
                if (ok) cuts.push_back(a);
            }
            if (!outside.empty() && (cuts.empty() || cuts.size() > 96)) return false;
            Word order = outside;
            sort(order.begin(), order.end(), [&](int a, int b) {
                auto val = [&](int j) {
                    int loss = 0;
                    for (int i : outside)
                        if (i != j) loss += 4 - caps[i][j];
                    return make_pair(loss, m.incident[j].size());
                };
                return val(a) > val(b);
            });
            Word rest = equal;
            sort(rest.begin(), rest.end(), [&](int a, int b) { return m.incident[a].size() > m.incident[b].size(); });
            order.insert(order.end(), rest.begin(), rest.end());
            Mask chosen[16]{};
            auto go = [&](auto&& self, int i, Mask used) -> bool {
                if (++lifts > 2000000) throw Limit();
                if (i == int(order.size())) {
                    if (!m.valid(x)) return false;
                    m.accept(x);
                    return true;
                }
                int p = order[i];
                Mask allowed[16];
                fill(allowed, allowed + n, all(m.d[p]));
                for (int c : m.incident[p]) {
                    Mask keep = 0;
                    bool ready = true;
                    for (auto [z, v] : m.clauses[c])
                        if (z == p)
                            keep = v;
                        else if (!fixed[z])
                            ready = false;
                    if (!ready) continue;
                    for (int r = 0; r < n; r++) {
                        bool hit = false;
                        for (auto [z, v] : m.clauses[c])
                            if (z != p && (v & one(x[z][r]))) {
                                hit = true;
                                break;
                            }
                        if (!hit && !(allowed[r] &= keep)) return false;
                    }
                }
                fixed[p] = true;
                if (m.d[p] == 2) {
                    for (Mask a : cuts) {
                        bool ok = true;
                        for (int j = 0; j < i; j++) {
                            int u = order[j];
                            Mask b = chosen[u];
                            int z = 4 - !(a & b) - !(a & ~b) - !(~a & b) - !(all(n) & ~a & ~b);
                            if (z != caps[u][p]) {
                                ok = false;
                                break;
                            }
                        }
                        if (!ok) continue;
                        chosen[p] = a;
                        for (int turn = 0; turn < (m.incident[p].empty() ? 1 : 2); turn++) {
                            bool good = true;
                            for (int r = 0; r < n; r++) {
                                x[p][r] = ((a >> r) & 1) ^ turn;
                                if (!(allowed[r] & one(x[p][r]))) {
                                    good = false;
                                    break;
                                }
                            }
                            if (good && self(self, i + 1, used)) return true;
                        }
                    }
                } else {
                    for (int j = 0; j < h; j++)
                        if (!(used & one(j))) {
                            auto& t = types[ids[j]];
                            int perm[D];
                            iota(perm, perm + D, 0);
                            do {
                                bool good = true;
                                for (int a = 0; a < D && good; a++)
                                    for (Mask z = t.part[a]; z; z &= z - 1) {
                                        int r = bit(z);
                                        x[p][r] = perm[a];
                                        if (!(allowed[r] & one(perm[a]))) {
                                            good = false;
                                            break;
                                        }
                                    }
                                if (good && self(self, i + 1, used | one(j))) return true;
                            } while (next_permutation(perm, perm + D));
                        }
                }
                fixed[p] = false;
                return false;
            };
            int old = m.best;
            go(go, 0, 0);
            return m.best < old;
        }

        // A first shape is determined up to symmetries by counts in
        // each anchor block, up to row/column swaps of that count matrix.
        Word key(const Shape& t) const {
            int p[D];
            iota(p, p + D, 0);
            Word best;
            do {
                Word z(q);
                for (int i = 0; i < q; i++)
                    for (int a : p) z[i] = 16 * z[i] + pop(t.part[a] & Q[i]);
                sort(z.begin(), z.end());
                if (best.empty() || z < best) best = z;
            } while (next_permutation(p, p + D));
            return best;
        }

        // Check all omitted binary columns together. All binary masks
        // including the constant partition are allowed. Flips do not
        // change intersection counts. Their total mutual shortfall must
        // include the known missing combinations, irrespective of which
        // columns realize them. Relaxing their names is safe.
        int binaryExtra(int slack) {
            if (outside.empty()) return 0;
            for (int p : outside) {
                if (m.d[p] != 2 || caps[anchor][p] != 2 * q) return 0;
                for (int j : equal)
                    if (caps[p][j] != 2 * D) return 0;
            }
            int allowed = 0;
            for (int i : outside)
                for (int j : outside)
                    if (j < i) allowed += 4 - caps[i][j];
            vector<pair<int, Mask>> v;
            for (Mask a = 0; a < one(n - 1); a++) {
                int z = 0;
                for (int j = 0; j < q; j++) z += !(Q[j] & a) + !(Q[j] & ~a);
                for (int j = 0; j < h && z <= slack; j++) {
                    auto& t = types[ids[j]];
                    z += absent(a, t) + absent(~a, t);
                }
                if (z <= slack) v.push_back({z, a});
            }
            sort(v.begin(), v.end());
            Mask used[16]{};
            int best = slack + 1;
            auto dfs = [&](auto&& self, int pos, int start, int sum, int pair) -> void {
                if (++binaryVisits > 200000000) throw Limit();
                if (pos == int(outside.size())) {
                    if (pair >= allowed) best = min(best, sum + pair - allowed);
                    return;
                }
                for (int i = start; i < int(v.size()) && best; i++) {
                    auto [cost, a] = v[i];
                    int lb = sum + (int(outside.size()) - pos) * cost;
                    if (lb + max(0, pair - allowed) >= best) break;
                    int p = pair;
                    for (int j = 0; j < pos; j++) {
                        Mask b = used[j];
                        p += !(a & b) + !(a & ~b) + !(~a & b) + !(all(n) & ~a & ~b);
                    }
                    if (lb + p - allowed >= best) continue;
                    used[pos] = a;
                    self(self, pos + 1, i, sum + cost, p);
                }
            };
            dfs(dfs, 0, 0, 0, 0);
            return best;
        }

        // Canonical counts for the first two copies. A block stores
        // D*D cell frequencies, each in a four-bit field. Reordering
        // block names of either copy and permuting anchor blocks is free.
        using Pairs = array<uint64_t, 16>;
        Pairs pairKey(const Shape& x, const Shape& y) const {
            int p[D], r[D];
            iota(p, p + D, 0);
            iota(r, r + D, 0);
            Pairs best;
            best.fill(~uint64_t(0));
            unsigned char cells[16][D][D]{};
            for (int i = 0; i < q; i++)
                for (int j = 0; j < D; j++)
                    for (int k = 0; k < D; k++) cells[i][j][k] = pop(Q[i] & x.part[j] & y.part[k]);
            do {
                do {
                    Pairs a{};
                    for (int i = 0; i < q; i++)
                        for (int j : p)
                            for (int k : r) a[i] = (a[i] << 4) + cells[i][j][k];
                    sort(a.begin(), a.end());
                    best = min(a, best);
                } while (next_permutation(r, r + D));
            } while (next_permutation(p, p + D));
            return best;
        }
        bool dfs(int dep, int spent) {
            ++visits;
            if (spent > target()) return true;
            if (dep == h) {
                int extra = binaryExtra(target() - spent);
                if (spent + extra <= target()) {
                    limit = min(limit, spent + extra);
                    if (extra == 0) lift();
                }
                return true;
            }
            auto& v = pool[dep];
            auto& w = pool[dep + 1];
            int r = h - dep;
            set<Word> seen;
            set<Pairs> seen2;
            for (int i = 0; i < int(v.size()); i++) {
                auto u = v[i];
                int left = target() - spent;
                if (u.cost * r > left) continue;
                auto& x = types[u.id];
                if (!dep && !seen.insert(key(x)).second) continue;
                if (dep == 1 && D <= 4 && !seen2.insert(pairKey(types[ids[0]], x)).second) continue;
                ids[dep] = u.id;
                if (r > 1) {
                    // Select the next copy with least current (cost,index).
                    // Each other copy still needs at least u.cost.
                    int cap = left - (r - 1) * u.cost, l = INF;
                    w.clear();
                    if ((effort += v.size()) > 45000000000LL) throw Limit();
                    for (int j = 0; j < int(v.size()); j++) {
                        auto z = v[j];
                        if (z.cost > cap || z.cost < u.cost || (z.cost == u.cost && j < i)) continue;
                        z.cost += miss(x, types[z.id]);
                        if (z.cost <= cap) {
                            w.push_back(z);
                            l = min(l, z.cost);
                        }
                    }
                    if (l == INF || l * (r - 1) > left - u.cost) continue;
                }
                if (!dfs(dep + 1, spent + u.cost)) return false;
            }
            return true;
        }
        bool split(int at, int low, int rows, int forced) {
            if (h * forced > target()) return true;
            if (at == q) {
                if (rows) return true;
                ++profiles;
                types.clear();
                pool[0].clear();
                Shape t{};
                auto gen = [&](auto&& self, int i, int d) -> void {
                    if (d + n - i < D) return;
                    if (i == n) {
                        int unary = 0;
                        for (int j = 0; j < q; j++) unary += absent(Q[j], t);
                        if (unary + (h - 1) * forced > target()) return;
                        int extra = 0;
                        for (Mask u : t.part) extra += max(0, D - pop(u));
                        if (unary + (h - 1) * (forced + extra) > target()) return;
                        t.unary = unary;
                        pool[0].push_back({int(types.size()), unary});
                        types.push_back(t);
                        return;
                    }
                    for (int j = 0; j < min(d + 1, D); j++) {
                        t.part[j] |= one(i);
                        self(self, i + 1, max(j + 1, d));
                        t.part[j] ^= one(i);
                    }
                };
                gen(gen, 0, 0);
                sort(types.begin(), types.end(), [](const Shape& x, const Shape& y) {
                    return x.unary != y.unary ? x.unary < y.unary : x.part < y.part;
                });
                for (int i = 0; i < int(types.size()); i++) pool[0][i] = {i, types[i].unary};
                return dfs(0, 0);
            }
            for (int i = rows / (q - at); i >= low; i--) {
                Q[at] = all(i) << (n - rows);
                if (!split(at + 1, i, rows - i, forced + max(0, D - i))) return false;
            }
            return true;
        }
        bool run() {
            if (!setup()) return false;
            bool ok = false;
            try {
                ok = split(0, 1, n, 0) && upper - (m.ideal - m.best) <= limit;
            } catch (const Limit&) {
            } catch (const bad_alloc&) {
            }
            m.packNodes += visits + binaryVisits;
            m.liftNodes += lifts;
            if (m.trace)
                cerr << "uniform projection rank " << D << " count " << h << " profiles " << profiles << " visits "
                     << visits << " binary " << binaryVisits << " comparisons " << effort << " lifts " << lifts
                     << " closed " << ok << " seconds " << since(m.t0) << "\n";
            if (ok) {
                ++m.cuts;
                ++m.bounds;
            }
            return ok;
        }
    };

    // Condition on two binary events and two implied symbols. Search
    // the other three four-way partitions before testing all remaining
    // binary cuts. All incidence guards are computed from the model.
    struct Dense {
        Model& m;
        using U = unsigned;
        int n, k;
        int a = -1, b = -1, c = -1, d = -1;
        Word rest, other, tied, free;
        int limited = -1, leftId = -1, rightId = -1, av = 0, bv = 0;
        vector<Word> cap;
        long long total = 0, paths = 0, tried = 0;
        int cut = 0;
        struct Col {
            U u[4]{};
        };
        Col A, B, C, D;
        U M;
        explicit Dense(Model& owner) : m(owner), n(m.n), k(m.k) {}
        int paircost(const Col& x, const Col& y, int base) {
            for (U i : x.u)
                for (U j : y.u) base -= (i & j) != 0;
            return max(0, base);
        }
        static int miss(const Col& t, int rank, int cap) {
            for (U x : t.u) cap -= min(rank, pop(x));
            return max(0, cap);
        }
        bool setup(bool seeding = false) {
            if (n < 11 || n > 15 || k > 25 || m.best == INF) return false;
            for (int v : m.d)
                if (v != 2 && v != 4) return false;
            auto root = m.initial();
            if (!m.propagate(root)) return false;
            // Two binary events imply one shared and one extra fixed symbol.
            for (int i = 0; i < k; i++)
                if (m.d[i] == 2)
                    for (int j = 0; j < k; j++)
                        if (m.d[j] == 2 && i != j)
                            for (int v = 0; v < 4; v++) {
                                auto x = root, y = root;
                                x[i][0] &= one(v & 1);
                                y[j][0] &= one(v >> 1);
                                if (!x[i][0] || !y[j][0] || !m.propagate(x) || !m.propagate(y)) continue;
                                int l = -1, r = -1;
                                for (int h = 0; h < k; h++)
                                    if (m.d[h] == 4 && pop(x[h][0]) == 1) {
                                        if (y[h][0] == x[h][0])
                                            r = h;
                                        else
                                            l = h;
                                    }
                                if (l >= 0 && r >= 0) {
                                    a = i;
                                    b = j;
                                    c = l;
                                    d = r;
                                    av = v & 1;
                                    bv = v >> 1;
                                }
                            }
            if (a < 0) return false;
            cap.assign(k, Word(k));
            int upper = 0;
            for (int p = 0; p < k; p++) {
                if (p != a && p != b && p != c && p != d) (m.d[p] == 4 ? rest : other).push_back(p);
                for (int q = 0; q < p; q++) {
                    int sum = 0;
                    for (U i = root[p][0]; i; i &= i - 1)
                        for (U j = root[q][0]; j; j &= j - 1) {
                            auto x = root;
                            x[p][0] = one(bit(i));
                            x[q][0] = one(bit(j));
                            sum += m.propagate(x);
                        }
                    upper += cap[p][q] = cap[q][p] = min(n, sum);
                }
            }
            cut = upper - (m.ideal - m.best) - 1;
            if (cut < 0) return true;
            if ((!seeding && cut > 23) || rest.size() != 3 || other.empty()) return false;
            for (int i = 0; i < k; i++) {
                int x = 0;
                for (int j = 0; j < k; j++)
                    if (i != j) x += max(0, cap[i][j] - (m.d[i] - 1) * m.d[j]);
                // For a missing D label also count the A-to-other
                // interactions outside that star. Every A row is in
                // one C,D cell, costing at least t-1 duplicates.
                if (i == d && cap[c][d] == n) {
                    int prior = max(0, n - (m.d[d] - 1) * m.d[c]), extra = INF;
                    for (int t = 0; t <= n; t++) {
                        int cost = max(0, t - 1 - prior);
                        for (int p : rest) cost += max(0, cap[a][p] - min(t, m.d[p]) - min(n - t, m.d[p]));
                        extra = min(extra, cost);
                    }
                    x += extra;
                }
                if (!seeding && x <= cut) return false;
            }
            auto forced = root;
            forced[a][0] = one(av);
            if (!m.propagate(forced)) return false;
            for (int p : rest) {
                if (cap[p][b] != 8 || cap[p][c] != n || cap[p][d] != n) return false;
                for (int j : rest)
                    if (j != p && cap[p][j] != n) return false;
                if (cap[p][a] == 7 && pop(forced[p][0]) == 3 && limited == -1)
                    limited = p;
                else if (cap[p][a] != 8)
                    return false;
            }
            if (limited == -1) return false;
            for (int p : other) {
                if (cap[p][b] != 4) return false;
                if (cap[p][a] == 3 && pop(forced[p][0]) == 1)
                    tied.push_back(p);
                else if (cap[p][a] == 4)
                    free.push_back(p);
                else
                    return false;
                for (int j = 0; j < k; j++)
                    if (m.d[j] == 4 && cap[p][j] != 8) return false;
            }
            for (int p : other)
                for (int q : other)
                    if (q < p && cap[p][q] != 4) {
                        if (cap[p][q] != 3 || cap[a][p] != 4 || cap[a][q] != 4 || leftId != -1) return false;
                        leftId = p;
                        rightId = q;
                    }
            if (leftId < 0) return false;
            M = all(n);
            return true;
        }
        int against(const Col& x, int p, const Word& targets) {
            int t = 0;
            for (int q : targets) t += miss(x, m.d[q], cap[p][q]);
            return t;
        }
        int tag[16];
        U key(const Col& q) {
            U val = 0;
            for (int i = 0; i < 4; i++)
                for (U x = q.u[i]; x; x &= x - 1) val |= U(i) << (2 * (n - 1 - bit(x)));
            return val;
        }
        // Minimum row word among equal-price candidates in a completion.
        // An inversion on tied rows could always be sorted to improve it.
        bool ordered(const Col& q) {
            int label[16];
            for (int j = 0; j < 4; j++)
                for (U x = q.u[j]; x; x &= x - 1) label[bit(x)] = j;
            for (int i = 1; i < n; i++)
                if (tag[i] >= 0 && label[tag[i]] > label[i]) return false;
            return true;
        }
        void tags() {
            // Pack the four anchor labels into a byte. A matching key
            // means the two rows can be transposed in the continuation.
            int key[16] = {}, last[256];
            fill(last, last + 256, -1);
            const Col* anchor[4] = {&A, &B, &C, &D};
            for (int h = 0; h < 4; h++)
                for (int j = 1; j < 4; j++) {
                    U z = anchor[h]->u[j];
                    for (; z; z &= z - 1) key[bit(z)] |= j << (2 * h);
                }
            for (int i = 0; i < n; i++) {
                tag[i] = last[key[i]];
                last[key[i]] = i;
            }
        }

        struct Opt {
            Col q;
            int price;
            U code;
        };
        vector<Opt> pool;
        int price[32768];
        int touch(U x, const Col& y) { return !!(x & y.u[0]) + !!(x & y.u[1]) + !!(x & y.u[2]) + !!(x & y.u[3]); }
        vector<U> row[16][26];
        int penalty(U x) { return 2 * pop(x) - touch(x, C) - touch(x, D) + 4 - touch(x, A) - touch(x, B); }
        void form(int amount) {
            pool.clear();
            for (int r = 0; r < n; r++)
                for (int j = 0; j <= amount; j++) row[r][j].clear();
            for (U x = 1; x <= M; x++) {
                int v = penalty(x);
                if (pop(x) < 2) v += other.size();
                price[x] = v;
                if (v <= amount) row[bit(x)][v].push_back(x);
            }
            for (int h = 0; h <= amount; h++)
                for (auto e : row[0][h]) {
                    U y = M ^ e;
                    if (pop(y) < 3) continue;
                    for (int j = 0; j <= amount - h; j++)
                        for (auto f : row[bit(y)][j])
                            if ((f & y) == f) {
                                U z = y ^ f;
                                if (pop(z) < 2) continue;
                                int remain = amount - h - j;
                                int lb = 0;
                                for (const Col* t : {&C, &D})
                                    for (auto r : t->u) lb += max(0, pop(z & r) - 2);
                                if (lb > remain) continue;
                                for (int l = 0; l <= remain; l++)
                                    for (auto g : row[bit(z)][l])
                                        if ((g & z) == g && g != z) {
                                            U w = z ^ g;
                                            int u = h + j + l + price[w];
                                            if (u <= amount) pool.push_back({{e, f, g, w}, u});
                                        }
                            }
                }
        }
        long long survivors = 0, vis = 0, ed = 0, joined = 0;
        Col taken[3];
        // Type counts determine the orbit under common row permutations.
        set<array<int, 7>> tables;
        bool novel() {
            array<int, 7> best;
            best.fill(INF);
            int idx[4] = {0, 1, 2, 3};
            do {
                array<int, 7> z{};
                z[0] = pop(A.u[0]);
                z[1] = pop(A.u[0] & B.u[0]);
                for (int i : idx) {
                    z[2] = 17 * z[2] + pop(C.u[i] & B.u[0]);
                    for (int j = 0; j < 4; j++) z[3 + j] = 17 * z[3 + j] + pop(C.u[i] & D.u[j]);
                }
                sort(z.begin() + 4, z.end());
                best = min(best, z);
            } while (next_permutation(idx + 1, idx + 4));
            return tables.insert(best).second;
        }
        using Option = pair<int, U>;
        Word assign;
        // Recover a labeled incumbent if possible. Only a valid suite can
        // change the global lower bound. Failure never prunes a branch.
        void lift() {
            vector<Word> x(k, Word(n, -1));
            int spent = 0;
            vector<Col> col(k);
            col[a] = A;
            col[b] = B;
            col[c] = C;
            col[d] = D;
            int first = 0;
            while (first < 3 && touch(A.u[0], taken[first]) > 3) ++first;
            if (first == 3) return;
            col[limited] = taken[first];
            int h = 0;
            for (int p : rest)
                if (p != limited) {
                    if (h == first) h++;
                    col[p] = taken[h++];
                }
            Word ids{a, b, c, d};
            for (int p : rest) ids.push_back(p);
            for (int p : other) {
                ids.push_back(p);
                col[p].u[0] = assign[p];
                col[p].u[1] = M ^ assign[p];
            }
            auto solve = [&](auto&& self, int i) -> bool {
                if (++spent > 10000) return false;
                if (i == k) {
                    if (!m.valid(x)) return false;
                    m.accept(x);
                    return true;
                }
                int p = ids[i];
                Word label(m.d[p]);
                iota(label.begin(), label.end(), 0);
                do {
                    if ((p == a && label[0] != av) || (p == b && label[0] != bv)) continue;
                    for (int j = 0; j < m.d[p]; j++)
                        for (U u = col[p].u[j]; u; u &= u - 1) x[p][bit(u)] = label[j];
                    bool ok = true;
                    for (int t : m.incident[p])
                        for (int r = 0; r < n && ok; r++) {
                            bool sat = false;
                            for (auto [q, mask] : m.clauses[t])
                                if (x[q][r] < 0 || mask & one(x[q][r])) {
                                    sat = true;
                                    break;
                                }
                            if (!sat) ok = false;
                        }
                    if (ok && self(self, i + 1)) return true;
                } while (next_permutation(label.begin(), label.end()));
                fill(x[p].begin(), x[p].end(), -1);
                return false;
            };
            solve(solve, 0);
        }
        long long cutNodes = 0;
        int cross(U x, U y) { return !(x & y) + !(x & ~y) + !(y & ~x); }
        // Select the endpoints of the forbidden combination first.
        // A perfect cut has to split every nonsingleton block.
        vector<array<uint64_t, 64>> splitBits;
        array<uint64_t, 64> roots[2];
        bool screen(int left) {
            // Even with no perfect cuts the budget may cover all shortfalls.
            if (left >= int(free.size() + tied.size())) return true;
            if (n > 13) return true;
            int x = 0, y = 0, target = int(free.size()) - left;
            for (int i = 0; i < (1 << (n - 7)); i++) {
                auto v = roots[0][i] | roots[1][i];
                if (!v) continue;
                for (auto& p : taken) {
                    v &= splitBits[p.u[0]][i] & splitBits[p.u[1]][i] & splitBits[p.u[2]][i] & splitBits[p.u[3]][i];
                    if (!v) break;
                }
                x += pc(v & roots[0][i]);
                y += pc(v & roots[1][i]);
                if (x >= target && max(0, int(free.size()) - x) + max(0, int(tied.size()) - y) <= left) return true;
            }
            return false;
        }
        // Zero-price cuts split every block other than prepaid singletons.
        // The tied group must also be constant on the first event.
        void prepare() {
            if (n > 13) return;
            if (splitBits.empty()) {
                splitBits.resize(M + 1);
                for (U x = 1; x <= M; x++)
                    for (U y = 1; y <= M / 2; y++)
                        if (pop(x) < 2 || ((x & y) && (x & ~y))) splitBits[x][y / 64] |= uint64_t(1) << (y % 64);
            }
            for (int i = 0; i < (1 << (n - 7)); i++) {
                uint64_t v = ~uint64_t(0);
                for (auto& p : {B, C, D})
                    for (auto x : p.u)
                        if (x) v &= splitBits[x][i];
                roots[0][i] = v & splitBits[A.u[0]][i] & splitBits[A.u[1]][i];
                roots[1][i] = v & (pop(A.u[0]) == 1 ? ~uint64_t(0) : ~splitBits[A.u[0]][i]) & splitBits[A.u[1]][i];
            }
        }

        bool done(int left) {
            if (!screen(left)) return true;
            ++survivors;
            vector<Option> options[2];
            int zero[2]{};
            for (U x = 1; x <= M / 2; x++) {
                int v = 0;
                for (const Col* p : {&C, &D, &taken[0], &taken[1], &taken[2]}) {
                    for (U z : p->u)
                        if (pop(z) > 1) v += !(z & x) || !(z & ~x);
                    if (v > left) break;
                }
                if (v > left) continue;
                for (U z : B.u)
                    if (pop(z) > 1) v += !(z & x) || !(z & ~x);
                if (v > left) continue;
                int eq = 0;
                for (U z : A.u)
                    if (z) eq += !(z & x) || !(z & ~x);
                int u = v + eq - (pop(A.u[0]) == 1 || pop(A.u[1]) == 1);
                if (u <= left) {
                    options[0].push_back({u, x});
                    zero[0] += u == 0;
                }
                if ((!(A.u[0] & x) || !(A.u[0] & ~x)) && v + eq - 1 <= left) {
                    options[1].push_back({v + eq - 1, x});
                    zero[1] += v + eq == 1;
                }
            }
            // Each nonperfect occurrence and each extra perfect copy
            // consumes one unit, even for the pair with a missing cell.
            if (max(0, int(free.size()) - zero[0]) + max(0, int(tied.size()) - zero[1]) > left) return true;
            for (auto& v : options) sort(v.begin(), v.end());
            Word ids{leftId, rightId};
            ids.insert(ids.end(), tied.begin(), tied.end());
            for (int p : free)
                if (p != leftId && p != rightId) ids.push_back(p);
            assign.resize(k);
            // Outside the exceptional pair each positive unary or repeated
            // perfect cut costs at least one. In each suffix the unaries
            // are sorted, and the current index cannot be free again.
            int count = int(ids.size()), endT = 2 + int(tied.size());
            int reserveT = max(0, endT - 2 - zero[1]);
            auto dfs = [&](auto&& self, int pos, int start, int room) -> bool {
                if (++cutNodes > 200000000000LL) throw Limit();
                if (pos == int(ids.size())) {
                    if (m.trace)
                        cerr << "projected spare " << room << " at " << total << " after " << since(m.t0) << "\n";
                    lift();
                    return false;
                }
                auto& v = options[cap[a][ids[pos]] == 3];
                for (int i = start; i < int(v.size()); i++) {
                    auto [pay, x] = v[i];
                    if (pay > room) break;
                    int owed = 0;
                    if (pos >= 2) {
                        int g = pos < endT;
                        int remaining = (g ? endT : count) - pos - 1;
                        if (pay)
                            owed = remaining * pay;
                        else
                            owed = max(0, remaining - (zero[g] - 1 - i));
                        if (g) owed += max(0, count - endT - zero[0]);
                    } else {
                        // The two exceptional cuts can match, in which case
                        // at least one unit is already paid on their edge.
                        owed = reserveT + max(0, count - endT - zero[0]);
                        if (pos == 0) owed += pay;
                    }
                    if (pay + owed > room) break;
                    if (pos == 1) {
                        int z = cross(x, assign[leftId]);
                        if (!z) continue;
                        pay += z - 1;
                    } else
                        for (int j = 0; j < pos && pay <= room; j++) pay += cross(x, assign[ids[j]]);
                    if (pay + owed > room) continue;
                    assign[ids[pos]] = x;
                    if (!self(self, pos + 1, pos == 1 || pos + 1 == 2 + int(tied.size()) ? 0 : i, room - pay))
                        return false;
                }
                return true;
            };
            return dfs(dfs, 0, 0, left);
        }

        using L = uint64_t;
        struct Code {
            L x = 0, y = 0;
        };
        static constexpr L hx = (1ULL << 0) | (1ULL << 2) | (1ULL << 5) | (1ULL << 9) | (1ULL << 14) | (1ULL << 20) |
                                (1ULL << 27) | (1ULL << 35) | (1ULL << 44) | (1ULL << 54);
        static constexpr L hy = (1ULL << 10) | (1ULL << 22) | (1ULL << 35) | (1ULL << 49);
        static constexpr L lx = ((1ULL << 55) - 1) ^ hx, ly = ((1ULL << 50) - 1) ^ hy;
        static int pc(L t) {
#ifdef _MSC_VER
            return int(__popcnt64(t));
#else
            return __builtin_popcountll(t);
#endif
        }
        static int joint(Code a, Code b) {
            L x = a.x & b.x, y = a.y & b.y;
            return pc(((((x & lx) + lx) | x) & hx)) + pc(((((y & ly) + ly) | y) & hy));
        }
        Code encode(const Col& q) {
            Code p{};
            for (U v : q.u)
                for (U s = v; s; s &= s - 1) {
                    int r = bit(s);
                    if (!r) continue;
                    int t = r * (r - 1) / 2;
                    L m = v & all(r);
                    if (r <= 10)
                        p.x |= m << t;
                    else
                        p.y |= m << (t - 55);
                }
            return p;
        }
        struct Item {
            Code c;
            int p, id;
        };
        vector<Item> plain;
        struct Last {
            Code c;
            L cut;
            int i;
        };
        vector<Last> bucket[26];
        L split[8192]{}, m1[8192]{}, m2[8192]{};
        bool small = false;
        int freeCount = 0;
        L covers(const Col& p) { return split[p.u[0]] & split[p.u[1]] & split[p.u[2]] & split[p.u[3]]; }
        // Compress the surviving free cuts to one word when possible.
        // An all-ones mask is optimistic when this is not possible.
        L freeBits = 0;
        bool bothLists = false;
        inline int lower(L u) {
            if (!small) return 0;
            int v = freeCount - pc(freeBits & u);
            return bothLists ? max(0, v) + max(0, int(tied.size()) - pc(u & ~freeBits)) : v;
        }
        bool narrow(const Col& p, int left) {
            freeCount = int(free.size());
            if (n > 13) {
                small = false;
                return true;
            }
            U rows[64];
            int h = 0;
            small = true;
            bothLists = false;
            for (int g = 0; g < 2; g++) {
                bool overflow = false;
                for (int i = 0; i < (1 << (n - 7)); i++) {
                    L v = roots[g][i] & splitBits[p.u[0]][i] & splitBits[p.u[1]][i] & splitBits[p.u[2]][i] &
                          splitBits[p.u[3]][i];
                    if (h + pc(v) > 64) {
                        overflow = true;
                        break;
                    }
                    for (; v; v &= v - 1) {
#ifdef _MSC_VER
                        rows[h++] = 64 * i + int(_tzcnt_u64(v));
#else
                        rows[h++] = 64 * i + int(__builtin_ctzll(v));
#endif
                    }
                }
                if (g == 0) {
                    if (overflow) {
                        small = false;
                        return true;
                    }
                    if (h + left < freeCount) return false;
                    freeBits = h == 64 ? ~L(0) : (L(1) << h) - 1;
                } else if (!overflow)
                    bothLists = true;
            }
            for (int i = 0; i < n; i++) {
                L t = 0;
                for (int j = 0; j < h; j++) t |= L((rows[j] >> i) & 1) << j;
                m1[one(i)] = t;
                m2[one(i)] = ~t;
                split[one(i)] = ~L(0);
            }
            for (U x = 1; x <= M; x++)
                if (U y = x & (x - 1)) {
                    U e = x ^ y;
                    L u = m1[x] = m1[y] | m1[e], v = m2[x] = m2[y] | m2[e];
                    split[x] = u & v;
                }
            return true;
        }
        struct Slice {
            Col a, b, c, d;
            int left;
        };
        bool queueing = false;
        vector<Slice> tasks;
        // Row maps preserve the two binary anchors and the two four-way
        // anchor partitions. In the suffix only their unordered pair matters.
        // A cap on collected maps sacrifices pruning, never a candidate.
        using RowMap = array<unsigned char, 16>;
        vector<RowMap> maps;
        void stabilizer() {
            maps.clear();
            U part[4][16]{};
            int h = 0;
            for (auto p : {A, B, C, D}) {
                for (U x : p.u)
                    for (U y = x; y; y &= y - 1) part[h][bit(y)] = x;
                ++h;
            }
            RowMap perm{};
            constexpr size_t limit = 128;
            for (int reverse = 0; reverse <= 1; reverse++) {
                auto visit = [&](auto&& self, int r, U possible) -> void {
                    if (maps.size() >= limit) return;
                    if (!possible) {
                        int j = 0;
                        while (j < n && perm[j] == j) ++j;
                        if (j < n) maps.push_back(perm);
                        return;
                    }
                    U p = possible & part[0][r] & part[1][r];
                    for (int i = 0; p && i < r; i++) {
                        for (int c = 2; c < 4; c++) {
                            U x = part[c ^ reverse][perm[i]];
                            p &= (part[c][r] & one(i)) ? x : ~x;
                        }
                    }
                    for (; p; p &= p - 1) {
                        perm[r] = bit(p);
                        self(self, r + 1, possible ^ one(perm[r]));
                    }
                };
                visit(visit, 0, M);
            }
        }
        bool least(const Col& p) {
            if (maps.empty()) return true;
            int label[16];
            for (int j = 0; j < 4; j++)
                for (U x = p.u[j]; x; x &= x - 1) label[bit(x)] = j;
            for (const auto& perm : maps) {
                int rank[4] = {-1, -1, -1, -1}, h = 0;
                for (int i = 0; i < n; i++) {
                    int& x = rank[label[perm[i]]];
                    if (x < 0) x = h++;
                    if (x < label[i]) return false;
                    if (x > label[i]) break;
                }
            }
            return true;
        }

        using PriceVec = array<signed char, 1024>;
        vector<PriceVec> blockBills, cutFee;
        U freeAllow[1024], tiedAllow[1024];
        PriceVec basePrice[2], combo[2];
        vector<Option> choices[2], bins[2][26];
        Word cutIds;
        // Precompute indicator of a nonsingleton missed block on each cut.
        void binaryAnchor() {
            if (blockBills.empty()) {
                blockBills.resize(2048);
                cutFee.resize(1024);
                for (int x = 1; x < 1024; x++)
                    for (int y = 1; y < 1024; y++) cutFee[x][y] = cross(x, y);
                for (U z = 1; z < 2048; ++z)
                    if (pop(z) > 1)
                        for (U x = 1; x < 1024; ++x) blockBills[z][x] = (!(z & x) || !(z & ~x));
                cutIds = {leftId, rightId};
                cutIds.insert(cutIds.end(), tied.begin(), tied.end());
                for (int p : free)
                    if (p != leftId && p != rightId) cutIds.push_back(p);
                assign.resize(k);
            }
            basePrice[0][0] = basePrice[1][0] = 80;
            for (U x = 1; x < 1024; ++x) {
                int v = 0;
                for (const Col* p : {&B, &C, &D})
                    for (U z : p->u) v += blockBills[z][x];
                int eq = 0;
                for (U z : A.u)
                    if (z) eq += !(z & x) || !(z & ~x);
                basePrice[0][x] = v + eq - (pop(A.u[0]) == 1 || pop(A.u[1]) == 1);
                basePrice[1][x] = (!(A.u[0] & x) || !(A.u[0] & ~x)) ? v + eq - 1 : 80;
            }
        }
        bool quickPack(int left) {
            // For each cut cost is an anchor term plus twelve indicators.
            // The invalid-cut sentinel is 80, hence no signed byte overflows.
            ++survivors;
            int zero[2]{};
            const auto& f = taken[0].u;
            const auto& g = taken[1].u;
            const auto& h = taken[2].u;
            auto get = [](const PriceVec& v, int i) { return _mm256_loadu_si256((const __m256i*)(v.data() + i)); };
            for (int i = 0; i < 1024; i += 32) {
                auto cost = [&](const U* t) {
                    auto xy = _mm256_add_epi8(get(blockBills[t[0]], i), get(blockBills[t[1]], i));
                    auto zw = _mm256_add_epi8(get(blockBills[t[2]], i), get(blockBills[t[3]], i));
                    return _mm256_add_epi8(xy, zw);
                };
                auto allcost = _mm256_add_epi8(_mm256_add_epi8(cost(f), cost(g)), cost(h));
                for (int z = 0; z < 2; z++) {
                    auto pay = _mm256_add_epi8(allcost, get(basePrice[z], i));
                    _mm256_storeu_si256((__m256i*)(combo[z].data() + i), pay);
                    zero[z] += pop((U)_mm256_movemask_epi8(_mm256_cmpeq_epi8(pay, _mm256_setzero_si256())));
                }
            }
            const int sizes[2] = {int(free.size()), int(tied.size())};
            int reserve[2] = {max(0, sizes[0] - zero[0]), max(0, sizes[1] - zero[1])};
            int slack = left - reserve[0] - reserve[1];
            if (slack < 0) return true;
            for (int z = 0; z < 2; z++) {
                int cap = slack + (reserve[z] > 0);
                auto& out = choices[z];
                out.clear();
                for (int j = 0; j <= cap; j++) bins[z][j].clear();
                auto bound = _mm256_set1_epi8((char)(cap + 1));
                for (int i = 0; i < 1024; i += 32) {
                    U w = U(_mm256_movemask_epi8(_mm256_cmpgt_epi8(bound, get(combo[z], i))));
                    for (; w; w &= w - 1) {
                        int x = i + bit(w), p = combo[z][x];
                        bins[z][p].push_back({p, x});
                    }
                }
                for (int j = 0; j <= cap; j++) out.insert(out.end(), bins[z][j].begin(), bins[z][j].end());
                if (out.empty() && sizes[z]) return true;
            }
            auto& options = choices;
            auto& ids = cutIds;
            // Outside the exceptional pair each positive unary or repeated
            // perfect cut costs at least one. In each suffix the unaries
            // are sorted, and the current index cannot be free again.
            int count = int(ids.size()), endT = 2 + int(tied.size());
            int reserveT = max(0, endT - 2 - zero[1]);
            const bool flagF = zero[0] <= 32, flagT = zero[1] <= 32;
            for (auto& v : choices)
                for (auto [cost, x] : v) {
                    U lo = 0, hi = 0;
                    auto& row = cutFee[x];
                    if (flagF)
                        for (int j = 0; j < zero[0]; j++) lo |= U(!row[choices[0][j].second]) << j;
                    if (flagT)
                        for (int j = 0; j < zero[1]; j++) hi |= U(!row[choices[1][j].second]) << j;
                    freeAllow[x] = lo;
                    tiedAllow[x] = hi;
                }
            auto dfs = [&](auto&& self, int pos, int start, int room, U freeLive, U tiedLive) -> bool {
                if (++cutNodes > 200000000000LL) throw Limit();
                if (pos == int(ids.size())) {
                    if (m.trace)
                        cerr << "projected spare " << room << " at " << total << " after " << since(m.t0) << "\n";
                    lift();
                    return false;
                }
                auto& v = options[cap[a][ids[pos]] == 3];
                for (int i = start; i < int(v.size()); i++) {
                    auto [pay, x] = v[i];
                    if (pay > room) break;
                    int owed = 0;
                    if (pos >= 2) {
                        int g = pos < endT;
                        int remaining = (g ? endT : count) - pos - 1;
                        if (pay)
                            owed = remaining * pay;
                        else
                            owed = max(0, remaining - (zero[g] - 1 - i));
                        if (g) owed += max(0, count - endT - zero[0]);
                    } else {
                        // The two exceptional cuts can match, in which case
                        // at least one unit is already paid on their edge.
                        owed = reserveT + max(0, count - endT - zero[0]);
                        if (pos == 0) owed += pay;
                    }
                    if (pay + owed > room) break;
                    if (pos == 1) {
                        int z = cutFee[x][assign[leftId]];
                        if (!z) continue;
                        pay += z - 1;
                    } else
                        for (int j = 0; j < pos && pay <= room; j++) pay += cutFee[x][assign[ids[j]]];
                    if (pay + owed > room) continue;
                    U fl = freeLive & freeAllow[x], tl = tiedLive & tiedAllow[x];
                    if (pos >= endT)
                        fl &= i >= 32 ? 0 : ~all(i);
                    else if (pos >= 2)
                        tl &= i >= 32 ? 0 : ~all(i);
                    int ft = flagF ? pop(fl) : zero[0], tt = flagT ? pop(tl) : zero[1];
                    int fneed = count - max(endT, pos + 1), tneed = max(0, endT - max(2, pos + 1));
                    if (pay + max(0, fneed - ft) + max(0, tneed - tt) + (pos == 0 ? pay : 0) > room) continue;
                    assign[ids[pos]] = x;
                    if (!self(self, pos + 1, pos == 1 || pos + 1 == 2 + int(tied.size()) ? 0 : i, room - pay, fl, tl))
                        return false;
                }
                return true;
            };
            return dfs(dfs, 0, 0, left, ~U(0), ~U(0));
        }

        // Price first, but within a price use lexicographic restricted-growth
        // order. A fixed catalog supplies this order and all equality edges.
        struct Basis11 {
            unsigned short u[4];
            L eq;
        };
        vector<L> equal11;
        int floor11 = 0;
        void catalog(int amount, int base) {
            floor11 = base;
            static const auto lists = [this] {
                array<vector<Basis11>, 2> v;
                Col q{};
                auto visit = [&](auto&& self, int row, int h) -> void {
                    if (h + 11 - row < 4) return;
                    if (row == 11) {
                        bool single = false;
                        Basis11 e{};
                        for (int j = 0; j < 4; j++) {
                            e.u[j] = (unsigned short)q.u[j];
                            single |= pop(q.u[j]) == 1;
                        }
                        e.eq = encode(q).x;
                        v[0].push_back(e);
                        if (!single) v[1].push_back(e);
                        return;
                    }
                    for (int j = 0; j < min(4, h + 1); j++) {
                        q.u[j] |= one(row);
                        self(self, row + 1, max(h, j + 1));
                        q.u[j] ^= one(row);
                    }
                };
                visit(visit, 0, 0);
                return v;
            }();
            pool.clear();
            equal11.clear();
            for (auto& e : lists[amount < int(other.size()) + 2]) {
                auto& u = e.u;
                int cost = price[u[0]] + price[u[1]] + price[u[2]] + price[u[3]];
                if (cost <= amount) {
                    pool.push_back({{u[0], u[1], u[2], u[3]}, cost});
                    equal11.push_back(e.eq);
                }
            }
        }

        // Removing one cut for each nonzero unary or charged pair leaves
        // at least F+T-left zero cuts. They must cross pairwise except
        // possibly the two endpoints of the one forbidden combination.
        static bool zeroPack(const U* nodes, int nf, int nt, int F, int T, int left) {
            int want = F + T - left, count = nf + nt;
            if (want <= 1 || count > 30 || count - want > 10) return true;
            U link[32]{};
            U base = all(nf);
            for (int i = 1; i < count; i++)
                for (int j = 0; j < i; j++) {
                    U a = nodes[i], b = nodes[j];
                    if (!(a & b) || !(a & ~b) || !(b & ~a)) {
                        link[i] |= one(j);
                        link[j] |= one(i);
                    }
                }
            int budget = 100;
            auto dfs = [&](auto&& self, U active, bool allow) -> bool {
                if (--budget < 0) return true;
                int have = min(F, pop(active & base)) + min(T, pop(active & ~base));
                if (have < want) return false;
                for (U u = active; u; u &= u - 1) {
                    int i = bit(u);
                    U v = link[i] & active;
                    if (!v) continue;
                    int j = bit(v);
                    U pair = one(i) | one(j);
                    // If both survive one allowance is consumed. No
                    // other neighbor of either endpoint may remain.
                    if (allow && i < nf && j < nf && nodes[i] != nodes[j]) {
                        U rest = active & ~(pair | v | link[j]);
                        F -= 2;
                        want -= 2;
                        bool ok = self(self, rest, false);
                        F += 2;
                        want += 2;
                        if (ok) return true;
                    }
                    return self(self, active ^ one(i), allow) || self(self, active ^ one(j), allow);
                }
                return true;
            };
            return dfs(dfs, all(count), true);
        }
        // One bit per eligible binary cut occurrence, separated by group.
        template <int H>
        struct Masks {
            L w[H];
            Masks operator&(const Masks& y) const {
                Masks r;
                for (int i = 0; i < H; ++i) r.w[i] = w[i] & y.w[i];
                return r;
            }
        };
        // Fixed order = (unary, restricted-growth word). A partition can be
        // kept as a candidate only if its own shortfall and two minimum
        // unaries fit. Monotonicity also applies after adding interactions.
        // Both arrays below are indexed by (price, binary shortfall).
        template <int H>
        bool indexed(int left, int m0) {
            using Sets = Masks<H>;
            struct Box {
                Sets u;
                L key;
                int i;
            };
            const int F = int(free.size()), T = int(tied.size());
            // Reindex the root masks once instead of changing the index for each pivot.
            vector<Sets> masks(M + 1);
            auto full = Sets{}, fonly = Sets{};
            U rootNode[64 * H];
            auto append = [&](int h, U v, int g) {
                rootNode[h] = v;
                L b = L(1) << (h % 64);
                int w = h / 64;
                full.w[w] |= b;
                if (!g) fonly.w[w] |= b;
                for (; v; v &= v - 1) masks[v & -v].w[w] |= b;
            };
            int h = 0;
            for (int g = 0; g < 2; g++)
                for (int j = 0; j < (1 << (n - 7)); j++) {
                    for (L v = roots[g][j]; v; v &= v - 1) {
#ifdef _MSC_VER
                        append(h++, 64 * j + int(_tzcnt_u64(v)), g);
#else
                        append(h++, 64 * j + int(__builtin_ctzll(v)), g);
#endif
                    }
                }
            auto tmp = masks;
            for (U x = 1; x <= M; x++) {
                U e = x & -x, y = x ^ e;
                if (!y) {
                    for (int q = 0; q < H; q++) tmp[x].w[q] = ~tmp[x].w[q];
                } else {
                    for (int q = 0; q < H; q++) {
                        masks[x].w[q] = masks[e].w[q] | masks[y].w[q];
                        tmp[x].w[q] = tmp[e].w[q] | tmp[y].w[q];
                    }
                }
            }
            for (U x = 1; x <= M; x++) masks[x] = pop(x) > 1 ? masks[x] & tmp[x] : full;
            auto debt = [&](Sets u) {
                int z = 0, t = 0;
                for (int i = 0; i < H; i++) {
                    z += pc(u.w[i] & fonly.w[i]);
                    t += pc(u.w[i] & ~fonly.w[i]);
                }
                return max(0, F - z) + max(0, T - t);
            };
            auto clash = [](L a, L b) {
                L x = a & b;
                return pc(((((x & lx) + lx) | x) & hx));
            };
            vector<Box> initial[26][26], priced[26][26];
            int low = 99, high = 0;
            for (int i = 0; i < m0; i++) {
                auto& v = pool[i];
                auto& r = v.q.u;
                auto u = masks[r[0]] & masks[r[1]] & masks[r[2]] & masks[r[3]];
                int d = debt(u);
                if (v.price + d + 2 * floor11 > left) continue;
                initial[v.price][d].push_back({u, equal11[i], i});
                low = min(low, v.price);
                high = max(high, v.price);
            }
            if (low * 3 > left) return true;
            int top = min(F + T, left - 3 * low);
            struct Layer {
                int cost, d;
            };
            Layer active[676];
            for (int p = low; p * 3 <= left; p++)
                for (int h = 0; h <= left - 3 * p && h <= top; h++)
                    for (const Box& r : initial[p][h]) {
                        taken[0] = pool[r.i].q;
                        if (!ordered(taken[0]) || !least(taken[0])) continue;
                        int x = left - p, nb = 0, best = x + 1;
                        // In a feasible pair, the first one scanned can reserve s
                        // for the later one. The second can reserve best from earlier
                        // admitted options. Each new best is >= the current s.
                        for (int s = p; s <= high; s++) {
                            int z = x - min(s, best) - s;
                            if (z < h) break;
                            for (int j = 0; j <= z && j <= top; j++) {
                                auto& src = initial[s][j];
                                if (src.empty()) continue;
                                // Count the complete scanned range, even entries
                                // subsequently excluded by the ordering tie.
                                ed += src.size();
                                for (auto& v : src) {
                                    if (s == p && v.i < r.i) continue;
                                    auto cut = r.u & v.u;
                                    int owed = debt(cut);
                                    if (owed > z) continue;
                                    int y = s + clash(v.key, r.key);
                                    if (y + owed > x - min(s, best)) continue;
                                    auto& out = priced[y][owed];
                                    if (out.empty()) active[nb++] = {y, owed};
                                    out.push_back({cut, v.key, v.i});
                                    best = min(best, y);
                                }
                            }
                        }
                        // Either bin's shortfall alone must fit before the joint
                        // cost of the last two columns. Skip entire products.
                        for (int j = 0; j < nb; j++)
                            for (int k = j; k < nb; k++) {
                                auto a = active[j], b = active[k];
                                int rr = x - a.cost - b.cost;
                                if (rr < max(a.d, b.d)) continue;
                                auto& Y = priced[a.cost][a.d];
                                auto& Z = priced[b.cost][b.d];
                                for (int q = 0; q < int(Y.size()); q++) {
                                    auto& f = Y[q];
                                    int start = j == k ? q : 0;
                                    ed += Z.size() - start;
                                    joined += Z.size() - start;
                                    for (int s = start; s < int(Z.size()); s++) {
                                        auto& g = Z[s];
                                        int owe = debt(f.u & g.u);
                                        if (owe > rr) continue;
                                        int rem = rr - clash(f.key, g.key);
                                        if (rem < owe) continue;
                                        taken[1] = pool[f.i].q;
                                        taken[2] = pool[g.i].q;
                                        if (touch(A.u[0], taken[0]) == 4 && touch(A.u[0], taken[1]) == 4 &&
                                            touch(A.u[0], taken[2]) == 4)
                                            continue;
                                        int count = 0, nfree = 0;
                                        U nodes[32];
                                        for (int v = 0; v < H && count <= 30; v++) {
                                            L w = f.u.w[v] & g.u.w[v];
                                            nfree += pc(w & fonly.w[v]);
                                            for (; w && count <= 30; w &= w - 1) {
#ifdef _MSC_VER
                                                int i = int(_tzcnt_u64(w));
#else
                                                int i = int(__builtin_ctzll(w));
#endif
                                                nodes[count++] = rootNode[v * 64 + i];
                                            }
                                        }
                                        if (count <= 30 && !zeroPack(nodes, nfree, count - nfree, F, T, rem)) continue;
                                        if (!quickPack(rem)) return false;
                                    }
                                }
                            }
                        for (int j = 0; j < nb; j++) priced[active[j].cost][active[j].d].clear();
                        if (ed > 20000000000000LL) throw Limit();
                    }
            return true;
        }
        bool compact(int left, int m0) {
            binaryAnchor();
            int f = 0, t = 0;
            for (int i = 0; i < 16; i++) {
                f += pc(roots[0][i]);
                t += pc(roots[1][i]);
            }
            if (f + t <= 64) return indexed<1>(left, m0);
            if (f + t <= 128) return indexed<2>(left, m0);
            if (f + t <= 256) return indexed<4>(left, m0);
            if (f + t > 1024) return indexed<32>(left, m0);
            return indexed<16>(left, m0);
        }

        bool finish(int left) {
            if (!novel()) return true;
            if (queueing) {
                tasks.push_back({A, B, C, D, left});
                return true;
            }
            ++total;

            int mn = miss(C, 4, n) + miss(D, 4, n) + miss(A, 4, 8) + miss(B, 4, 8);
            // Charge all three slots as full binary partners and refund
            // exactly one missing cell. One slot must realize the restriction.
            left += 1;
            if (mn * 3 > left) return true;
            form(left / 3);
            if (pool.empty()) return true;
            int f = 100;
            for (auto& z : pool) f = min(f, z.price);
            if (f * 3 > left) return true;
            if (n == 11) {
                catalog(left - 2 * f, f);
                int m0 = int(pool.size());
                paths += m0;
                if (paths > 50000000000LL) throw Limit();
                tags();
                prepare();
                stabilizer();
                return compact(left, m0);
            }
            if (left - 2 * f > left / 3) form(left - 2 * f);
            tags();
            prepare();
            for (auto& p : pool) p.code = key(p.q);
            sort(pool.begin(), pool.end(),
                 [](auto& x, auto& y) { return x.price == y.price ? x.code < y.code : x.price < y.price; });
            paths += pool.size();
            if (paths > 50000000000LL) throw Limit();
            int m0 = int(pool.size());
            if ((total % 2000 == 1) && m.trace)
                cerr << "A " << total << " left " << left << " min " << f << " pool " << m0 << " pairs " << ed
                     << " hits " << survivors << " cuts " << cutNodes << " time " << since(m.t0) << "\n";

            plain.clear();
            for (int i = 0; i < m0; i++) plain.push_back({encode(pool[i].q), pool[i].price, i});
            for (int i = 0; i < m0 && 3 * pool[i].price <= left; i++) {
                if (!ordered(pool[i].q)) continue;
                taken[0] = pool[i].q;
                int x = left - pool[i].price;
                int p0 = plain[i].p;
                if (!narrow(taken[0], x - 2 * p0)) continue;
                for (int j = 0; j <= x; j++) bucket[j].clear();
                for (int p = i; p < m0 && plain[p].p <= x - p0; p++) {
                    int y = plain[p].p + joint(plain[i].c, plain[p].c);
                    ++ed;
                    if (y > x - p0) continue;
                    L cut = small ? covers(pool[p].q) : ~L(0);
                    if (y + lower(cut) > x - p0) continue;
                    bucket[y].push_back({plain[p].c, cut, p});
                }
                // The remaining two slots are unordered. Bin them by
                // updated price, and test each affordable pair of bins.
                for (int j = p0; 2 * j <= x; j++)
                    for (int k = j; k + j <= x; k++) {
                        auto& Y = bucket[j];
                        auto& Z = bucket[k];
                        int rr = x - j - k;
                        for (int p = 0; p < int(Y.size()); p++) {
                            auto& f = Y[p];
                            int s0 = k == j ? p : 0;
                            ed += Z.size() - s0;
                            for (int r = s0; r < int(Z.size()); r++) {
                                auto& g = Z[r];
                                int owed = lower(f.cut & g.cut);
                                if (owed > rr) continue;
                                int rem = rr - joint(f.c, g.c);
                                if (rem < 0 || rem < owed) continue;
                                taken[1] = pool[f.i].q;
                                taken[2] = pool[g.i].q;
                                if (touch(A.u[0], taken[0]) == 4 && touch(A.u[0], taken[1]) == 4 &&
                                    touch(A.u[0], taken[2]) == 4)
                                    continue;
                                if (!done(rem)) return false;
                            }
                        }
                    }
                if (ed > 20000000000000LL) throw Limit();
            }
            return true;
        }
        bool counts(int left) {
            int pay =
                against(D, d, other) + against(D, d, rest) + paircost(D, B, cap[b][d]) + paircost(D, A, cap[a][d]);
            if (pay > left) return true;
            left -= pay;
            C = {};
            C.u[0] = A.u[0];
            int room = left - miss(B, 4, cap[b][c]) - miss(A, 4, cap[a][c]);
            auto rec = [&](auto&& self, int r, int h, int start, int debt) -> bool {
                if (debt > room || h + n - r < 4) return true;
                if (r == n) {
                    ++tried;
                    int v = left - paircost(A, C, cap[a][c]) - paircost(B, C, cap[b][c]) - debt - against(C, c, other) -
                            against(C, c, rest);
                    if (v < 0) return true;
                    return finish(v + against(A, a, rest) + against(B, b, rest) + against(C, c, rest) +
                                  against(D, d, rest));
                }
                U u = one(r), g = 0;
                for (U x : D.u)
                    if (u & x) g = x;
                bool tied = !!(g & (u << 1)) && (!!(B.u[0] & u) == !!(B.u[0] & (u << 1)));
                for (int i = start; i < min(h + 1, 4); i++) {
                    int add = (g & C.u[i]) != 0;
                    C.u[i] |= u;
                    if (!self(self, r + 1, max(i + 1, h), tied ? i : 0, debt + add)) return false;
                    C.u[i] ^= u;
                }
                return true;
            };
            return rec(rec, pop(A.u[0]), 1, 0, pop(A.u[0]) - 1);
        }
        bool pass() {
            if (cap[c][d] != n) return false;
            for (int t = 0; t <= n; t++)
                for (int i = 0; i <= t; i++)
                    for (int j = 0; j <= n - t; j++) {
                        A.u[0] = all(t);
                        A.u[1] = A.u[0] ^ M;
                        B.u[0] = all(i) | (all(j) << t);
                        B.u[1] = B.u[0] ^ M;
                        int left = cut - paircost(A, B, cap[a][b]) - against(A, a, other) - against(B, b, other) -
                                   against(A, a, rest) - against(B, b, rest);
                        if (left < 0) continue;
                        if (!t || t == n) continue;  // full-rank condition
                        for (int x = t + j; x <= n - 3; x++)
                            for (int y = 1; y < n - x - 1; y++)
                                for (int z = 1; z <= y && x + y + z < n; z++) {
                                    int w = n - x - y - z;
                                    if (w > z) continue;
                                    D.u[0] = all(x);
                                    D.u[1] = all(y) << x;
                                    D.u[2] = all(z) << (x + y);
                                    D.u[3] = all(w) << (x + y + z);
                                    if (!counts(left)) return false;
                                }
                    }
            return true;
        }
        // Optional primal heuristic. Run only after setup() built all four anchors,
        // the binary groups and M. No proposal from this routine proves an upper bound.
        void improve() {
            if ((n != 11 && n != 12) || rest.size() != 3 || other.size() > 14 || tied.empty() || free.size() < 2 ||
                limited < 0 || leftId < 0 || rightId < 0 || tied.size() + free.size() != other.size() || M != all(n))
                return;
            const int nt = int(tied.size()), nf = int(free.size()), H = 1 << (n - 1);
            const int na = cap[a][limited] - m.d[limited], nb = cap[b][limited] - m.d[limited];
            if (na < 2 || na >= m.d[limited] || nb < na || nb + 1 > n - 6) return;
            int baseMax = 0;
            for (int p = 0; p < k; p++)
                for (int q = 0; q < p; q++) baseMax += min(n, m.d[p] * m.d[q]);
            auto room = [&] { return baseMax - (m.ideal - m.best) - 1; };
            using Byte = unsigned char;
            // Canonical binary cuts omit the last row on their displayed side.
            // The price against a block is one if the block is monochromatic.
            vector<Byte> cost((M + 1) * H);
            for (U z = 1; z <= M; z++)
                for (int x = 0; x < H; x++) cost[z * H + x] = !(z & x) || !(z & ~x);
            vector<Byte> split(H * H);
            for (int z = 1; z < H; z++)
                for (int x = 0; x < H; x++) split[z * H + x] = cost[z * H + x] + cost[(M ^ z) * H + x];
            // The five partitions are the limited one, C, D, and two unrestricted ones.
            Col q[5]{};
            alignas(32) Byte curr[2048], next[2048];
            Word ids = tied;
            ids.push_back(leftId);
            ids.push_back(rightId);
            for (int p : free)
                if (p != leftId && p != rightId) ids.push_back(p);
            assign.resize(k);
            vector<Option> opt[2];
            int packs = 0;
            auto complete = [&](const Byte* x, int spare) {
                // Try recovering all binary cuts while these partitions are fixed.
                // Tied cuts must be constant on the first class of A. Their one missing
                // pair has already been charged, as has the forced missing cell
                // between leftId and rightId.
                ++packs;
                for (auto& v : opt) v.clear();
                for (int y = 1; y < H; y++) {
                    int h = x[y] >> 6, u = x[y] & 63;
                    if (u <= spare) opt[h].push_back({u, U(y)});
                    if (h && u < spare) opt[0].push_back({u + 1, U(y)});
                }
                if (opt[0].empty() || opt[1].empty()) return;
                for (auto& v : opt) sort(v.begin(), v.end());
                int budget = 1500;
                auto dfs = [&](auto&& self, int pos, int from, int left) -> bool {
                    if (--budget < 0) return true;
                    if (pos == int(ids.size())) {
                        C = q[1];
                        D = q[2];
                        taken[0] = q[0];
                        taken[1] = q[3];
                        taken[2] = q[4];
                        lift();  // Checks the input clauses and recounts pair coverage in m.accept().
                        return true;
                    }
                    auto& v = opt[pos < nt];
                    for (int j = from; j < int(v.size()); j++) {
                        auto [pay, y] = v[j];
                        if (pay > left) break;
                        if (pos == nt + 1) {
                            if (!split[y * H + assign[leftId]]) continue;
                            pay--;
                        }
                        for (int l = 0; l < pos && pay <= left; l++) pay += split[y * H + assign[ids[l]]];
                        if (pay > left) continue;
                        assign[ids[pos]] = y;
                        int z = (pos + 1 == nt || pos == nt + 1) ? 0 : j;
                        if (self(self, pos + 1, z, left - pay)) return true;
                    }
                    return false;
                };
                dfs(dfs, 0, 0, spare);
            };
            uint64_t state = 1;
            auto draw = [&] {
                state ^= state >> 12;
                state ^= state << 25;
                state ^= state >> 27;
                return unsigned((state * 2685821657736338717ULL) >> 32);
            };
            auto pick = [&](int h) { return int((uint64_t(draw()) * h) >> 32); };
            // On short row sets scarcity of compatible cuts dominates. Price the
            // remaining pairs explicitly, taking one marginal minimum per step.
            auto greedy = [&](const Byte* x, int paid) {
                alignas(32) Byte work[2048];
                const int last = nt + nf;
                U chosen[16] = {};
                for (int p = 0; p < last; p++) {
                    auto mn = _mm256_set1_epi8(127);
                    for (int z = 0; z < H; z += 32) {
                        auto v = _mm256_load_si256((const __m256i*)((p ? work : x) + z));
                        if (p)
                            v = _mm256_add_epi8(
                                v, _mm256_loadu_si256((const __m256i*)(split.data() + chosen[p - 1] * H + z)));
                        if (p == 0 || p == nt) v = _mm256_xor_si256(v, _mm256_set1_epi8(64));
                        _mm256_store_si256((__m256i*)(work + z), v);
                        mn = _mm256_min_epu8(mn, v);
                    }
                    auto h = _mm_min_epu8(_mm256_castsi256_si128(mn), _mm256_extracti128_si256(mn, 1));
                    h = _mm_min_epu8(h, _mm_srli_si128(h, 8));
                    h = _mm_min_epu8(h, _mm_srli_si128(h, 4));
                    h = _mm_min_epu8(h, _mm_srli_si128(h, 2));
                    h = _mm_min_epu8(h, _mm_srli_si128(h, 1));
                    int low = _mm_extract_epi8(h, 0);
                    paid += low + (p < nt);
                    auto val = _mm256_set1_epi8(char(low));
                    int start = pick(H / 32) * 32;
                    for (int j = 0; j < H; j += 32) {
                        int z = (start + j) & (H - 1);
                        auto v = _mm256_load_si256((const __m256i*)(work + z));
                        U take = _mm256_movemask_epi8(_mm256_cmpeq_epi8(v, val));
                        if (z == 0) take &= ~1u;
                        if (take) {
                            chosen[p] = z + bit(take);
                            break;
                        }
                    }
                    if (!chosen[p]) return INF / 1000;
                }
                // Require a missing cell for the exceptional free pair. If none
                // is already available, copy a cut over a different position.
                int left = -1, right = -1, gain = -INF;
                for (int u = nt; u < last; u++)
                    for (int v = nt; v < last; v++)
                        if (u != v) {
                            auto rank = [&](int j) {
                                return work[chosen[j]] + split[chosen[j] * H + chosen[last - 1]];
                            };
                            if (split[chosen[u] * H + chosen[v]]) {
                                left = u;
                                right = v;
                                gain = 0;
                                break;
                            }
                            int save = rank(u) - 2 - rank(v);
                            if (save > gain) {
                                left = u;
                                right = v;
                                gain = save;
                            }
                        }
                if (!split[chosen[left] * H + chosen[right]]) {
                    paid -= gain;
                    chosen[left] = chosen[right];
                }
                if (paid <= room() && packs < 10000) {
                    ++packs;
                    if (left > right) swap(left, right);
                    swap(chosen[nt], chosen[left]);
                    swap(chosen[nt + 1], chosen[right]);
                    for (int i = 0; i < last; i++) assign[ids[i]] = chosen[i];
                    C = q[1];
                    D = q[2];
                    taken[0] = q[0];
                    taken[1] = q[3];
                    taken[2] = q[4];
                    lift();
                }
                return paid;
            };
            int reps = n == 11 ? 64 : 192, steps = n == 11 ? 4400 : 6200;
            for (int run = 0; run < reps; run++) {
                // Prefer event sizes that can touch every allowed class of limited.
                // Also try one fewer B row. Vary overlap without changing row orbits.
                int t = na, w = nb - (run % 4 == 2), i = t - (run % 4 != 0 && run % 4 != 3);
                U ca = all(t), cb = all(i) | (all(w - i) << t);
                A = Col{ca, M ^ ca};
                B = Col{cb, M ^ cb};
                bool same = (run % 4 == 2);
                for (int h = 0; h < 5; h++) {
                    U pinned = h == 1 && !same ? ca : h == 2 || h == 1 ? (ca | cb) : 0;
                    q[h] = Col{pinned};
                    int offset = h == 0 ? 2 : 1;
                    for (int r = 0; r < n; r++)
                        if (!(pinned & one(r))) q[h].u[(offset++) % 4] |= one(r);
                }
                for (int y = 0; y < H; y++) {
                    int val =
                        cost[ca * H + y] * 64 + cost[(M ^ ca) * H + y] + cost[cb * H + y] + cost[(M ^ cb) * H + y];
                    for (auto& col : q)
                        for (U z : col.u) val += cost[z * H + y];
                    curr[y] = Byte(val);
                }
                int startPacks = packs;
                auto evaluate = [&](const Byte* price) {
                    int loss = paircost(A, B, 4);
                    for (int h = 0; h < 5; h++) {
                        loss += paircost(A, q[h], 8) + paircost(B, q[h], 8);
                        for (int l = 0; l < h; l++) loss += paircost(q[l], q[h], n);
                    }
                    // Count the cuts in the two pools at marginal prices 0, 1 and 2.
                    int f0 = 0, f1 = 0, f2 = 0, r0 = 0, r1 = 0, r2 = 0;
                    for (int y = 0; y < H; y += 32) {
                        auto v = _mm256_load_si256((const __m256i*)(price + y));
                        auto count = [&](int val) {
                            return pop(_mm256_movemask_epi8(_mm256_cmpeq_epi8(v, _mm256_set1_epi8(char(val)))));
                        };
                        f0 += count(0);
                        f1 += count(1);
                        f2 += count(2);
                        r0 += count(64);
                        r1 += count(65);
                        r2 += count(66);
                    }
                    int pay = loss + nt + 1;
                    // A search priority only. Repeats beyond the first have
                    // marginal cost at least two. The free pool can also use
                    // tied cuts in completion with an extra charge.
                    int f = max(0, nf - f0) + max(0, nf - f0 - f1) + max(0, nf - 2 * f0 - f1 - f2);
                    int r = max(0, nt - r0) + max(0, nt - r0 - r1) + max(0, nt - 2 * r0 - r1 - r2);
                    int old = m.best;
                    if (n == 11) {
                        pay = greedy(price, loss);
                        f = r = 0;
                    } else if (pay + f + r <= room() && packs - startPacks < 256)
                        complete(price, room() - pay);
                    if (m.trace && old > m.best) cerr << "primal restart " << run << " attempts " << packs << "\n";
                    return (pay + f + r) * 100 - 8 * min(2 * nf, f0) - min(4 * nf, f1) - 10 * min(3 * nt, r0) -
                           3 * min(5 * nt, r1);
                };
                int value = evaluate(curr);
                double temp = 165., decay = pow(9. / temp, 1. / steps);
                for (int it = 0; it < steps; it++, temp *= decay) {
                    int h = pick(5), r = pick(n), s = pick(n);
                    if (same && h == 2) h = 1;
                    auto old = q[h];
                    int x = 0, y = 0;
                    while (!(old.u[x] & one(r))) x++;
                    bool swapRows = pick(5) != 0;
                    if (swapRows) {
                        while (!(old.u[y] & one(s))) y++;
                    } else
                        y = pick(4);
                    if (x == y) continue;
                    U toggle = one(r) ^ (swapRows ? one(s) : 0);
                    q[h].u[x] ^= toggle;
                    q[h].u[y] ^= toggle;
                    if (pop(q[h].u[x]) < 2 || (h == 0 && (q[0].u[1] & ca)) ||
                        (h == 1 && ((same ? ca | cb : ca) & ~q[1].u[0])) || (h == 2 && ((ca | cb) & ~q[2].u[0]))) {
                        q[h] = old;
                        continue;
                    }
                    bool both = same && h == 1;
                    if (both) q[2] = q[1];
                    // Update only changed monochromatic-block costs. The low six
                    // bits hold a price (at most 23 here) and bit 6 marks a
                    // constant-on-A cut. Interactions add at most 26.
                    for (int z = 0; z < H; z += 32) {
                        auto load = [&](U u) { return _mm256_loadu_si256((const __m256i*)(cost.data() + u * H + z)); };
                        auto before = _mm256_add_epi8(load(old.u[x]), load(old.u[y]));
                        auto after = _mm256_add_epi8(load(q[h].u[x]), load(q[h].u[y]));
                        auto diff = _mm256_sub_epi8(after, before);
                        if (both) diff = _mm256_add_epi8(diff, diff);
                        auto now = _mm256_add_epi8(_mm256_load_si256((const __m256i*)(curr + z)), diff);
                        _mm256_store_si256((__m256i*)(next + z), now);
                    }
                    int trial = evaluate(next);
                    if (trial <= value || draw() + .5 < 4294967296. * exp((value - trial) / temp)) {
                        value = trial;
                        memcpy(curr, next, H);
                    } else {
                        q[h] = old;
                        if (both) q[2] = old;
                    }
                }
            }
            if (m.trace) cerr << "dense primal " << packs << " pack attempts at " << since(m.t0) << " s\n";
        }

        // All workers re-use the same projection and have private costs,
        // incumbents and caches. Only a complete pass is a proof.
        bool blocks() {
            tasks.clear();
            queueing = true;
            if (!pass()) return false;
            queueing = false;
            int count = min<int>(m.jobs, max<size_t>(tasks.size(), 1));
            shuffle(tasks.begin(), tasks.end(), mt19937(22531));
            atomic<size_t> next(0), closed(0);
            atomic<bool> stop(false);
            atomic<long long> evaluated(0), witnesses(0), visited(0), lastPairs(0), packs(0);
            mutex report;
            vector<thread> pool;
            vector<Word> improved;
            int best = m.best;
            if (m.trace) cerr << "slices " << tasks.size() << " workers " << count << " budget " << cut << "\n";
            auto worker = [&]() {
                try {
                    Model copy = m;
                    copy.trace = false;
                    auto local = make_unique<Dense>(copy);
                    if (!local->setup() || local->cut != cut) {
                        stop = true;
                        return;
                    }
                    while (!stop.load()) {
                        auto id = next++;
                        if (id >= tasks.size()) break;
                        const auto& j = tasks[id];
                        local->A = j.a;
                        local->B = j.b;
                        local->C = j.c;
                        local->D = j.d;
                        local->tables.clear();
                        local->total = local->paths = local->survivors = local->ed = local->joined = local->cutNodes =
                            0;
                        bool ok = local->finish(j.left);
                        visited += local->paths;
                        lastPairs += local->joined;
                        packs += local->survivors;
                        evaluated += local->ed;
                        witnesses += local->cutNodes;
                        if (!ok || local->total != 1 || copy.best != m.best) {
                            stop = true;
                            lock_guard<mutex> hold(report);
                            if (copy.best < best) {
                                best = copy.best;
                                improved = copy.suite;
                            }
                            return;
                        }
                        auto q = ++closed;
                        if (m.trace && q % 1000 == 0) {
                            lock_guard<mutex> hold(report);
                            cerr << "completed " << q << "/" << tasks.size() << " pairs " << evaluated.load()
                                 << " cuts " << witnesses.load() << " seconds " << since(m.t0) << endl;
                        }
                    }
                } catch (...) {
                    stop = true;
                }
            };
            try {
                for (int h = 1; h < count; h++) pool.emplace_back(worker);
            } catch (...) {
                stop = true;
            }
            worker();
            for (auto& t : pool) t.join();
            total = closed.load();
            ed = evaluated.load();
            paths = visited.load();
            cutNodes = witnesses.load();
            if (m.trace && n == 11)
                cerr << "range comparisons " << ed - lastPairs.load() << " final pairs " << lastPairs.load()
                     << " binary menus " << packs.load() << endl;
            if (!improved.empty()) {
                m.accept(improved);
                return false;
            }
            return !stop.load() && closed.load() == tasks.size();
        }
        bool run() {
            if (!setup()) return false;
            if (cut < 0) return true;
            try {
                int stop = cut;
                while (stop >= 0) {
                    int old = m.best;
                    cut = stop;
                    tables.clear();
                    cutNodes = total = 0;
                    bool ok = n <= 12 ? blocks() : pass();
                    if (m.trace)
                        cerr << "four-block anchors " << total << " generated " << paths << " comparisons " << ed
                             << " binary " << cutNodes << " proved " << ok << " at " << since(m.t0) << "\n";
                    m.packNodes += total + cutNodes;
                    if (ok) return true;
                    if (m.best >= old) return false;
                    stop -= old - m.best;
                }
                return true;
            } catch (const Limit&) {
                return false;
            } catch (const bad_alloc&) {
                return false;
            }
        }
    };

    // Test a necessary equality case on five four-level parameters, a
    // binary mask B and one binary pair with exactly three supported pairs.
    // Three orthogonal columns are called rows, columns and E. X is
    // orthogonal to all three. The large Y block must contain B.
    static bool countOA(int u, int z, int xycap) {
        using Plane = array<Mask, 4>;
        constexpr Mask whole = 65535;
        Plane rows{}, cols{};
        for (int r = 0; r < 4; r++)
            for (int c = 0; c < 4; c++) {
                rows[r] |= one(4 * r + c);
                cols[c] |= one(4 * r + c);
            }
        auto transversal = [](const Plane& p, Mask x) {
            for (Mask m : p)
                if (pop(m & x) > 1) return false;
            return true;
        };
        auto splits = [](Mask x, Mask y) { return (x & y) && (~x & y); };
        auto orth = [](const Plane& p, const Plane& q) {
            int t = 0;
            for (Mask x : p)
                for (Mask y : q) t += bool(x & y);
            return t;
        };
        vector<Plane> latin;
        Plane m{};
        auto build = [&](auto&& self, int r) -> void {
            if (r == 4) {
                latin.push_back(m);
                return;
            }
            Word v{0, 1, 2, 3};
            do {
                bool ok = true;
                for (int c = 0; c < 4; c++)
                    if (cols[c] & m[v[c]]) {
                        ok = false;
                        break;
                    }
                if (ok) {
                    for (int c = 0; c < 4; c++) m[v[c]] ^= one(4 * r + c);
                    self(self, r + 1);
                    for (int c = 0; c < 4; c++) m[v[c]] ^= one(4 * r + c);
                }
            } while (r && next_permutation(v.begin(), v.end()));
        };
        build(build, 0);
        for (const auto& E : latin) {
            // First row and first column of E are reduced by independent
            // relabellings. The first row of X is reduced too.
            bool reduced = true;
            for (int r = 0; r < 4; r++)
                if (!(E[r] & one(4 * r))) reduced = false;
            if (!reduced) continue;
            for (const auto& X : latin)
                if (orth(E, X) == 16) {
                    Word full;
                    Word perm{0, 1, 2, 3};
                    do {
                        Mask x = 0;
                        for (int r = 0; r < 4; r++) x |= one(4 * r + perm[r]);
                        if (transversal(E, x)) full.push_back(x);
                    } while (next_permutation(perm.begin(), perm.end()));
                    Word cuts;
                    for (Mask v = 1; v < 32768; v++)
                        if (pop(v) != 8) {
                            bool ok = true;
                            for (auto* p : {&E, &X})
                                for (Mask h : *p)
                                    if (!splits(v, h)) ok = false;
                            for (int j = 0; j < 4; j++)
                                if (!splits(v, rows[j]) || !splits(v, cols[j])) ok = false;
                            if (ok) cuts.push_back(v);
                        }
                    for (Mask B : full)
                        for (int pos = 0; pos < (u == 4 ? 1 : 16); pos++) {
                            Mask big = B | (u == 5 ? one(pos) : 0);
                            if (pop(big) != u) continue;
                            bool match = false;
                            for (auto x : X)
                                if (pop(x & big) == z) match = true;
                            if (!match) continue;
                            for (Mask p : full)
                                if (!(p & big))
                                    for (Mask q : full)
                                        if (p < q && !(q & (p | big))) {
                                            Mask last = whole ^ (big | p | q);
                                            if (!transversal(rows, last) || !transversal(cols, last) ||
                                                !transversal(E, last))
                                                continue;
                                            if (orth(X, Plane{big, p, q, last}) < xycap) continue;
                                            // Three supported pairs require that at least one
                                            // cut is unbalanced. Each such cut splits every
                                            // level of X, Y, rows, columns, E and the B event.
                                            for (Mask v : cuts)
                                                if (splits(v, B) && splits(v, big) && splits(v, p) && splits(v, q) &&
                                                    splits(v, last))
                                                    return true;
                                        }
                        }
                }
        }
        return false;
    }

    bool frequencyBound(const Domains& base) {
        if (n < 16 || k > 32 || best == INF) return false;
        // Allowed pairs use the propagated root domains and normalized
        // direct clauses only. The adjacency degrees can only overestimate.
        vector<vector<Word>> deg(k, vector<Word>(k));
        vector<Word> cap(k, Word(k));
        int total = 0;
        for (int j = 0; j < k; j++)
            for (int i = 0; i < j; i++) {
                auto& a = deg[i][j];
                auto& b = deg[j][i];
                a.resize(d[i]);
                b.resize(d[j]);
                int t = 0;
                for (int v = 0; v < d[i]; v++)
                    if (base[i][0] & one(v)) {
                        Mask y = base[j][0];
                        for (const auto& C : clauses)
                            if (C.size() == 2 && C[0].first == i && C[1].first == j && !(C[0].second & one(v)))
                                y &= C[1].second;
                        a[v] = pop(y);
                        t += a[v];
                        for (; y; y &= y - 1) ++b[bit(y)];
                    }
                total += cap[i][j] = cap[j][i] = min(n, t);
            }
        const int target = ideal - best + 1;
        if (total < target) return true;
        // An event denotes one equality and its consequences in a row.
        struct Event {
            int p, v;
            vector<Mask> allowed;
        };
        vector<Event> events;
        for (int i = 0; i < k; i++)
            if (d[i] == 2)
                for (int v = 0; v < 2; v++)
                    if (base[i][0] & one(v)) {
                        auto temp = base;
                        temp[i][0] = one(v);
                        if (!propagate(temp)) continue;
                        Event e{i, v, {}};
                        for (auto& col : temp) e.allowed.push_back(col[0]);
                        events.push_back(std::move(e));
                    }
        map<tuple<int, int, int>, bool> seen;
        for (auto& A : events)
            for (auto& B : events)
                if (A.p != B.p)
                    for (int Y = 0; Y < k; Y++)
                        if (d[Y] == 4 && pop(A.allowed[Y]) == 1 && A.allowed[Y] == B.allowed[Y])
                            for (int X = 0; X < k; X++)
                                if (X != Y && d[X] == 4 && pop(A.allowed[X]) == 1) {
                                    const int p = A.p, q = B.p, x = bit(A.allowed[X]), y = bit(A.allowed[Y]);
                                    auto loss = [&](int i, int v, int t, int j) {
                                        auto& w = deg[i][j];
                                        int rest = accumulate(w.begin(), w.end(), 0) - w[v];
                                        return cap[i][j] - min(t, w[v]) - min(n - t, rest);
                                    };
                                    // Prepay four disjoint stars, leaving AB, BX and XY aside.
                                    Word la(n + 1), lb(n + 1), lx(n + 1), ly(n + 1);
                                    for (int t = 0; t <= n; t++)
                                        for (int k0 = 0; k0 < k; k0++) {
                                            if (k0 != p && k0 != q) la[t] += loss(p, A.v, t, k0);
                                            if (k0 != p && k0 != q && k0 != X) lb[t] += loss(q, B.v, t, k0);
                                            if (k0 != p && k0 != q && k0 != X && k0 != Y) {
                                                lx[t] += loss(X, x, t, k0);
                                                ly[t] += loss(Y, y, t, k0);
                                            }
                                        }
                                    auto equalityPattern = [&]() {
                                        if (n != 16) return false;
                                        Word w;
                                        for (int v = 0; v < k; v++)
                                            if (d[v] == 4 && v != X && v != Y && cap[X][v] == 16 && cap[Y][v] == 16 &&
                                                cap[q][v] == 8)
                                                w.push_back(v);
                                        for (int a : w)
                                            for (int b : w)
                                                if (b < a && cap[a][b] == 16)
                                                    for (int c : w)
                                                        if (c < b && cap[a][c] == 16 && cap[b][c] == 16) {
                                                            Word bins;
                                                            for (int v = 0; v < k; v++)
                                                                if (v != p && v != q && d[v] == 2 && cap[v][q] == 4 &&
                                                                    cap[v][X] == 8 && cap[v][Y] == 8 &&
                                                                    cap[v][a] == 8 && cap[v][b] == 8 && cap[v][c] == 8)
                                                                    bins.push_back(v);
                                                            for (int f : bins)
                                                                for (int g : bins)
                                                                    if (f != g && cap[f][g] == 3) return true;
                                                        }
                                        return false;
                                    };
                                    bool oa = equalityPattern(), done = true;
                                    long long coarse = 0, tests = 0;
                                    // t=|A|, i=|A and B|, j=|B outside A|. s and u are
                                    // the frequencies of X=x and Y=y, z their intersection.
                                    for (int t = 0; t <= n && done; t++)
                                        for (int i = 0; i <= t && done; i++)
                                            for (int j = 0; j <= n - t && done; j++) {
                                                int r = i + j;
                                                int ab = min(cap[p][q], (i != 0) + (j != 0) + (t != i) + (n != t + j));
                                                int bx = min({j + (i != 0), deg[q][X][B.v], r}) +
                                                         min(n - r, deg[q][X][1 - B.v]);
                                                int room = total - la[t] - lb[r] - cap[p][q] + ab - cap[q][X] + bx;
                                                if (room < target) continue;
                                                for (int s = t; s <= n && done; s++)
                                                    for (int u = t + j; u <= n && done; u++) {
                                                        if (room - lx[s] - ly[u] < target) continue;
                                                        for (int z = max(t, s + u - n); z <= min(s, u); z++) {
                                                            ++coarse;
                                                            int xy = min(cap[X][Y], (z != 0) + min(3, s - z) +
                                                                                        min(3, u - z) +
                                                                                        min(9, n - s - u + z));
                                                            int upper = room - lx[s] - ly[u] - cap[X][Y] + xy;
                                                            if (upper < target) continue;
                                                            if (upper == target && oa && r == 4 && s == 4 &&
                                                                (u == 4 || u == 5)) {
                                                                ++tests;
                                                                auto key = make_tuple(u, z, xy);
                                                                auto it = seen.find(key);
                                                                if (it == seen.end())
                                                                    it = seen.emplace(key, countOA(u, z, xy)).first;
                                                                if (!it->second) continue;
                                                            }
                                                            done = false;
                                                            break;
                                                        }
                                                    }
                                            }
                                    if (trace)
                                        cerr << "frequency flags " << p << "=" << A.v << " " << q << "=" << B.v << " "
                                             << X << "=" << x << " " << Y << "=" << y << " count tuples " << coarse
                                             << " forced orthogonality " << tests << " solved " << done << "\n";
                                    if (done) return true;
                                }
        return false;
    }

    bool boundAtRoot(const Domains& a, vector<Word>& x) {
        if (plain) return false;
        if (!noSplit && n >= 10) {
            if (!noPrices && agreement10::prove(n, d, clauses, best, jobs, trace)) {
                ++bounds;
                ++cuts;
                return true;
            }
            if (frequencyBound(a)) {
                ++bounds;
                ++cuts;
                return true;
            }
            if (tenBinaryBound(a)) return true;
            if (n >= 11 && n <= 12) {
                auto h = make_unique<Dense>(*this);
                if (h->setup(true) && h->cut >= 0) h->improve();
            }
            if (Dense(*this).run()) {
                ++bounds;
                ++cuts;
                return true;
            }
            if (n >= 11 && UniformProjection<3>(*this).run()) return true;
            if (ComponentBound(*this).run(a)) return true;
            if (Near(*this).run()) return true;
        }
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
            if (best != INF && n >= 10 && !plain) supportLB = profileFloor();
            if (best != INF && n >= 7 && count_if(d.begin(), d.end(), [](int x) { return x > 2; }) >= 2)
                anneal(n >= 9 ? 80 : 20);
            if (n >= 13 && best < INF && best > supportLB && !plain && count(d.begin(), d.end(), 3) < 4)
                anneal(540, 56000, 962);
            if (best < supportLB) throw runtime_error("profile bound violated");
            if (best != INF && best <= supportLB && supportLB) {
                ++bounds;
                ++cuts;
            }
            if (best != INF && best > supportLB) {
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
    m.jobs = max(1, flags[6]);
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
                    "usage: column_extended MODEL N [--jobs N] [--plain] [--trace] [--no-triples] [--no-repeat] "
                    "[--no-prices] [--no-split]");
            Word flags(7);
            for (int i = 3; i < argc; i++) {
                if (string(argv[i]) == "--jobs" && i + 1 < argc) {
                    flags[6] = stoi(argv[++i]);
                    need(flags[6] >= 1 && flags[6] <= 64);
                } else if (string(argv[i]) == "--no-triples")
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
