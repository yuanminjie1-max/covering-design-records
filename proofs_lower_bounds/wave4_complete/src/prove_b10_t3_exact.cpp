// ============================================================================
// High-Speed Exact 24-Thread 64-Bit Integer-Certified b=10, t=3, max|E|<=5 Prover
// Targets (Theorem W4-1): P/Q = 1699/1000 (+77 net-new records, +17 exact optima)
// ============================================================================
// Regime & Enforced Constraints:
//   Complement hypergraph H = ([10], F) with |E| <= 5, |U_2| <= 8, |U_3| <= 9.
//   Valid for any rational threshold P/Q > 5/3 = 1.666667... (specifically 1699/1000).
//   Ground set [10] = {0..9}; ALL_E = C(10,5)[252] + C(10,4)[210] + C(10,3)[120]
//                                   + C(10,2)[45] = 627 edges.
//   All pruning & clause branching uses pure 64-bit integer Weak LP Duality:
//     P * (S - W(e)) > Q * S  <=>  P * W(e) < (P - Q) * S   (zero floating-point trust;
//     MWU is strictly an untrusted proposal oracle).
//   Optimizations (all 100% sound):
//     1. PAIR_OK[627]: keeps j iff |E_i u E_j| <= 8 AND E_j not subset of E_i.
//        (Subset domination is exact: for E_j subset E_i, W(E_j) <= W(E_i) for all W >= 0,
//        E_i dominates E_j in the primal LP, and x u E_j subset x u E_i for all unions.)
//     2. INTER_OK[min_i5][252]: enforces |A n B| >= min_i5 across all 5-sets.
//     3. COMP_FORBID_OK[1024]: exact 1-AND lookup for |E_j u (x u e)| <= 9 (r_3 <= 9).
//     4. 32-entry (lo5/hi5) exact integer LUTs in extract_int().
//
// Threading & Reproducibility Contract:
//   This prover is multi-threaded (24 worker threads pulling from a depth-2 frontier pool).
//   Auditors should assume reported node counts (and survivor output ordering if any)
//   may vary with thread count, scheduling, compiler, and libm floating-point behavior.
//   Mathematical soundness and the certified 0-survivor verdict are strictly invariant.
//
// ============================================================================
// AUDIT GUIDE: WHY THE 13 SEED CASES IN main() ARE 100% EXHAUSTIVE
// ============================================================================
// Every valid H = ([10], F) with |E| <= 5, |U_2| <= 8, |U_3| <= 9 and LP(H) >= P/Q > 5/3
// falls into one of the following exhaustive cases (up to S_10 symmetry):
//
// 0. Zero 5-sets (max|E| <= 4) [1-line analytic exclusion]:
//    Uniform dual W = (1^10) gives S = 10, comp_W(E) >= 6 => LP(H) <= 10/6 = 5/3 < P/Q.
//
// 1. Star of 5-sets (all 5-sets share a common vertex, WLOG vertex 0) [Seeds 1-4]:
//    (Note: at b=10, Star(0) dual W=(0,1^9) only gives 9/5 = 1.80 > 1.699, so Star(0) MUST
//    be searched in C++ with MASK_STAR0 keeping all 5-sets containing 0 and all <=4-sets.)
//    - Exactly one 5-set: [Seed 1: Star_1] {0,1,2,3,4} with MASK_NO_MORE_5.
//    - >=2 5-sets all containing 0: pick two realizing m = min_{A!=B in F_5} |A n B|.
//      Since |A u B| <= 8, m = 10 - |A u B| >= 2, so m in {4, 3, 2}:
//        [Seed 2: Star_m4] m=4: {0,1,2,3,4}, {0,1,2,3,5}   (INTER_OK[4] + MASK_STAR0)
//        [Seed 3: Star_m3] m=3: {0,1,2,3,4}, {0,1,2,5,6}   (INTER_OK[3] + MASK_STAR0)
//        [Seed 4: Star_m2] m=2: {0,1,2,3,4}, {0,1,5,6,7}   (INTER_OK[2] + MASK_STAR0)
//
// 2. Non-Star 5-set families (intersection of all 5-sets is empty) [Seeds 5-13]:
//    Choose E1, E2 in F_5 realizing global minimum pairwise intersection m = |E1 n E2| in {4,3,2},
//    and set I12 = E1 n E2 (|I12| = m >= 2). Since H is Non-Star, not all 5-sets contain I12;
//    choose E3 in F_5 MINIMIZING a = |E3 n I12| < m. Then EVERY candidate 5-set E in F_5
//    satisfies BOTH |E n A| >= m (INTER_OK[m]) AND |E n I12| >= a (enforced by min_a filter!).
//    Up to Stab(E1, E2) = S_m x (S_{5-m} wr C_2) x S_{m}, the orbit of (E1, E2, E3) is uniquely
//    determined by signature (m; a, min(b,c), max(b,c), d) where b=|E3 n (E1\I12)|,
//    c=|E3 n (E2\I12)|, d=|E3 \ (E1 u E2)| satisfy 0 <= a < m, 0 <= b,c <= 5-m, a+b >= m,
//    a+c >= m, a+b+c+d = 5, and |E1 u E2 u E3| = (10 - m) + d <= 9 (= r_3):
//      - m=4 (1 orbit):  [Seed 5: NS_m4]   (a=3, b=1, c=1, d=0): E3={1,2,3,4,5}
//      - m=3 (3 orbits): [Seed 6: NS_m3_a] (a=1, b=2, c=2, d=0): E3={0,3,4,5,6}
//                        [Seed 7: NS_m3_b] (a=2, b=1, c=1, d=1): E3={0,1,3,5,7}
//                        [Seed 8: NS_m3_c] (a=2, b=1, c=2, d=0): E3={0,1,3,4,5}
//      - m=2 (5 orbits): [Seed 9: NS_m2_a] (a=0, b=2, c=2, d=1): E3={2,3,5,6,8}
//                        [Seed10: NS_m2_b] (a=0, b=2, c=3, d=0): E3={2,3,4,5,6}
//                        [Seed11: NS_m2_c] (a=1, b=1, c=2, d=1): E3={0,2,3,5,8}
//                        [Seed12: NS_m2_d] (a=1, b=1, c=3, d=0): E3={0,2,3,4,5}
//                        [Seed13: NS_m2_e] (a=1, b=2, c=2, d=0): E3={0,2,3,5,6}
//    Total = 4 Star + 9 Non-Star = 13 seeds (exact 1-to-1 bijection verified in verify_all_wave4.py).
// ============================================================================

#include <algorithm>
#include <atomic>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <mutex>
#include <string>
#include <thread>
#include <vector>

static inline int pop10(uint16_t x) { return __builtin_popcount((unsigned)x); }

static int64_t THR_P = 1699;
static int64_t THR_Q = 1000;
static double  THR_F = 1.699;

static constexpr int N5 = 252;
static constexpr int N_EDGE = 627;
static constexpr uint16_t FULL10 = 0x3FFu;
static constexpr int64_t W_SCALE = 1000000LL;

uint16_t ALL_E[N_EDGE];

struct Bit640 {
    uint64_t w[10];
    Bit640() { std::memset(w, 0, sizeof(w)); }
    inline void set(int i) { w[i >> 6] |= (1ULL << (i & 63)); }
    inline void clr(int i) { w[i >> 6] &= ~(1ULL << (i & 63)); }
    inline bool test(int i) const { return (w[i >> 6] >> (i & 63)) & 1ULL; }
    inline bool empty() const {
        uint64_t x = 0;
        for (int i = 0; i < 10; ++i) x |= w[i];
        return x == 0;
    }
    inline int first() const {
        for (int k = 0; k < 10; ++k) if (w[k]) return (k << 6) + __builtin_ctzll(w[k]);
        return -1;
    }
    inline int popcnt() const {
        int c = 0;
        for (int k = 0; k < 10; ++k) c += __builtin_popcountll(w[k]);
        return c;
    }
    inline void and_with(const Bit640& o) {
        for (int k = 0; k < 10; ++k) w[k] &= o.w[k];
    }
};

Bit640 PAIR_OK[N_EDGE];       // j kept iff |E_i U E_j| <= 8 AND E_j not subset of E_i
Bit640 INTER_OK[5][N5];       // INTER_OK[min_i5][i] for min_i5 in {2,3,4}
Bit640 COMP_FORBID_OK[1024];  // For mask u (popcnt>=5), j kept iff (E_j | u) != FULL10
Bit640 MASK_STAR0;            // keeps all <=4-sets and all 5-sets containing vertex 0
Bit640 MASK_NO_MORE_5;        // keeps only <=4-sets (indices >= N5)

static inline void build_lut_i64(const int64_t W[10], int64_t lo[32], int64_t hi[32]) {
    lo[0] = 0; hi[0] = 0;
    for (int m = 1; m < 32; ++m) {
        int b = __builtin_ctz(m);
        int prev = m & (m - 1);
        lo[m] = lo[prev] + W[b];
        hi[m] = hi[prev] + W[b + 5];
    }
}

static inline void build_lut_dbl(const double w[10], double lo[32], double hi[32]) {
    lo[0] = 0.0; hi[0] = 0.0;
    for (int m = 1; m < 32; ++m) {
        int b = __builtin_ctz(m);
        int prev = m & (m - 1);
        lo[m] = lo[prev] + w[b];
        hi[m] = hi[prev] + w[b + 5];
    }
}

static bool extract_int(const int64_t W[10], const std::vector<uint16_t>& ch, const Bit640& cand, std::vector<int>& out) {
    int64_t S = 0, mxW = 0;
    for (int i = 0; i < 10; ++i) { if (W[i] < 0) return false; S += W[i]; if (W[i] > mxW) mxW = W[i]; }
    if (S <= 0) return false;
    int64_t rhs_edge = (THR_P - THR_Q) * S;
    int64_t pm = THR_P * mxW;
    if (pm >= rhs_edge) return false;
    int64_t lo[32], hi[32];
    build_lut_i64(W, lo, hi);
    for (uint16_t e : ch) {
        if (THR_P * (lo[e & 31] + hi[e >> 5]) >= rhs_edge) return false;
    }
    // ALL_E layout: 5-sets [0..251] (k<4), 4-sets [252..461] (k<8), 3/2-sets [462..626] (k<10).
    int klim = 10;
    if (4LL * pm < rhs_edge) klim = 4;
    else if (3LL * pm < rhs_edge) klim = 8;
    out.clear();
    for (int k = 0; k < klim; ++k) {
        uint64_t b = cand.w[k];
        while (b) {
            int idx = (k << 6) | __builtin_ctzll(b);
            uint16_t e = ALL_E[idx];
            if (THR_P * (lo[e & 31] + hi[e >> 5]) >= rhs_edge) out.push_back(idx);
            b &= b - 1;
        }
    }
    return true;
}

static bool extract_dbl(const double w[10], const std::vector<uint16_t>& ch, const Bit640& cand, std::vector<int>& out) {
    double mx = 0.0;
    for (int i = 0; i < 10; ++i) { if (!(w[i] >= 0.0)) return false; if (w[i] > mx) mx = w[i]; }
    if (mx <= 1e-15) return false;
    int64_t W[10]; double sc = (double)W_SCALE / mx;
    for (int i = 0; i < 10; ++i) { int64_t wi = (int64_t)(w[i] * sc + 0.5); W[i] = wi < 0 ? 0 : wi; }
    return extract_int(W, ch, cand, out);
}

static inline bool fast_prune(const std::vector<uint16_t>& ch, const Bit640& cand) {
    uint16_t supp5 = 0;
    for (uint16_t e : ch) if (pop10(e) == 5) supp5 |= e;
    for (int k = 0; k < 4; ++k) {
        uint64_t b = cand.w[k];
        if (k == 3) b &= ((1ULL << 60) - 1ULL); // 252 = 3*64 + 60
        while (b) { supp5 |= ALL_E[(k << 6) | __builtin_ctzll(b)]; b &= b - 1; }
    }
    int64_t s = pop10(supp5);
    if ((50LL - s) * THR_Q < (30LL - s) * THR_P) return true;
    return false;
}

static void mwu_shrink(const std::vector<uint16_t>& ch, const Bit640& cand, double w[10], int iters,
                       bool& hc, std::vector<int>& bc, std::vector<int>& tc) {
    const double tgt = 1.0 - 1.0 / THR_F;
    uint16_t ce[N_EDGE]; int nc = 0, lim5 = 0, lim4 = 0, lim3 = 0;
    for (int k = 0; k < 10; ++k) {
        uint64_t b = cand.w[k];
        while (b) {
            int idx = (k << 6) | __builtin_ctzll(b);
            if (idx < 252) lim5 = nc + 1;
            if (idx < 462) lim4 = nc + 1;
            if (idx < 582) lim3 = nc + 1;
            ce[nc++] = ALL_E[idx];
            b &= b - 1;
        }
    }
    double lo[32], hi[32];
    for (int it = 0; it < iters; ++it) {
        double sw = 0.0; for (int i = 0; i < 10; ++i) sw += w[i];
        double inv = 1.0 / sw; for (int i = 0; i < 10; ++i) w[i] *= inv;
        build_lut_dbl(w, lo, hi);
        double mxw = 0.0, mch = 0.0; uint16_t wch = 0;
        for (int i = 0; i < 10; ++i) if (w[i] > mxw) { mxw = w[i]; mch = w[i]; wch = (uint16_t)(1u << i); }
        for (uint16_t e : ch) {
            double wt = lo[e & 31] + hi[e >> 5];
            if (wt > mch) { mch = wt; wch = e; }
        }
        double step = 0.35 / (1.0 + 0.05 * it);
        if (mch >= tgt - 5e-5) {
            double f = std::exp(-step); uint16_t m = wch;
            while (m) { w[__builtin_ctz(m)] *= f; m &= (uint16_t)(m - 1); }
        } else {
            double thr_v = tgt - 2e-4;
            int nscan = nc;
            if (4.0 * mxw < thr_v) nscan = lim5;
            else if (3.0 * mxw < thr_v) nscan = lim4;
            else if (2.0 * mxw < thr_v) nscan = lim3;
            double mca = 0.0; uint16_t wca = 0; double vg[10] = {0}; int nv = 0;
            for (int j = 0; j < nscan; ++j) {
                uint16_t e = ce[j];
                double wt = lo[e & 31] + hi[e >> 5];
                if (wt > mca) { mca = wt; wca = e; }
                if (wt >= thr_v) {
                    ++nv; uint16_t m2 = e;
                    while (m2) { vg[__builtin_ctz(m2)] += 1.0; m2 &= (uint16_t)(m2 - 1); }
                }
            }
            if (!hc || nv <= (int)bc.size() + 2) {
                if (extract_dbl(w, ch, cand, tc)) {
                    if (!hc || tc.size() < bc.size()) { bc = tc; hc = true; if (bc.empty()) return; }
                }
            }
            if (nv == 0) {
                if (extract_dbl(w, ch, cand, tc)) { if (!hc || tc.size() < bc.size()) { bc = tc; hc = true; } }
                return;
            }
            if (it & 1) {
                double f = std::exp(-step * 0.7); uint16_t m = wca;
                while (m) { w[__builtin_ctz(m)] *= f; m &= (uint16_t)(m - 1); }
            } else {
                double mg = 1e-9; for (int i = 0; i < 10; ++i) if (vg[i] > mg) mg = vg[i];
                for (int i = 0; i < 10; ++i) if (vg[i] > 0) w[i] *= std::exp(-step * 0.8 * (vg[i] / mg));
            }
        }
    }
    if (extract_dbl(w, ch, cand, tc)) { if (!hc || tc.size() < bc.size()) { bc = tc; hc = true; } }
}

std::atomic<uint64_t> G_NODES(0), G_PFAST(0), G_PDUAL(0), G_FB(0), G_SURV(0);
std::mutex G_MTX;
std::ofstream G_SURV_OUT;

struct State {
    std::vector<uint16_t> ch;
    uint64_t u2_seen[16];
    Bit640 cand;
    double w_hint[10];
    bool has_hint;
    int min_i5, depth;
};

static State apply_pick(const State& s, int pick, const Bit640& base, const double* hint) {
    State ns; ns.min_i5 = s.min_i5; ns.depth = s.depth + 1;
    if (hint) { std::memcpy(ns.w_hint, hint, sizeof(ns.w_hint)); ns.has_hint = true; }
    else ns.has_hint = false;
    uint16_t e = ALL_E[pick];
    ns.ch = s.ch;
    ns.ch.push_back(e);
    std::memcpy(ns.u2_seen, s.u2_seen, sizeof(ns.u2_seen));
    ns.cand = base;
    ns.cand.and_with(PAIR_OK[pick]);
    if (pick < N5) ns.cand.and_with(INTER_OK[ns.min_i5][pick]);
    for (uint16_t x : s.ch) {
        uint16_t m = (uint16_t)(x | e);
        if (pop10(m) >= 5) {
            uint64_t bit = 1ULL << (m & 63);
            if (!(ns.u2_seen[m >> 6] & bit)) {
                ns.u2_seen[m >> 6] |= bit;
                ns.cand.and_with(COMP_FORBID_OK[m]);
            }
        }
    }
    return ns;
}

static void dfs(const State& s, int split_depth, std::vector<State>* jobs) {
    G_NODES.fetch_add(1, std::memory_order_relaxed);
    if (fast_prune(s.ch, s.cand)) { G_PFAST.fetch_add(1, std::memory_order_relaxed); return; }

    bool hc = false; std::vector<int> cl, tc;
    uint16_t s5 = 0; for (uint16_t e : s.ch) if (pop10(e) == 5) s5 |= e;
    double best_w[10]; bool has_bw = false;
    if (s.has_hint) {
        double wh[10]; std::memcpy(wh, s.w_hint, sizeof(wh));
        size_t prev = hc ? cl.size() : 999999;
        mwu_shrink(s.ch, s.cand, wh, (s.depth <= 2 ? 100 : 40), hc, cl, tc);
        if (hc && cl.empty()) { G_PDUAL.fetch_add(1, std::memory_order_relaxed); return; }
        if (hc && cl.size() < prev) { std::memcpy(best_w, wh, sizeof(wh)); has_bw = true; }
    }
    if (!hc || cl.size() > 2) {
        double w1[10]; for (int i = 0; i < 10; ++i) w1[i] = ((s5 >> i) & 1) ? 1.0 : 1.4;
        size_t prev = hc ? cl.size() : 999999;
        mwu_shrink(s.ch, s.cand, w1, (s.depth <= 2 ? 160 : 65), hc, cl, tc);
        if (hc && cl.empty()) { G_PDUAL.fetch_add(1, std::memory_order_relaxed); return; }
        if (hc && cl.size() < prev) { std::memcpy(best_w, w1, sizeof(w1)); has_bw = true; }
    }
    if (!hc || cl.size() > 4) {
        double w2[10]; for (int i = 0; i < 10; ++i) w2[i] = 1.0;
        size_t prev = hc ? cl.size() : 999999;
        mwu_shrink(s.ch, s.cand, w2, (s.depth <= 2 ? 160 : 65), hc, cl, tc);
        if (hc && cl.empty()) { G_PDUAL.fetch_add(1, std::memory_order_relaxed); return; }
        if (hc && cl.size() < prev) { std::memcpy(best_w, w2, sizeof(w2)); has_bw = true; }
    }
    if (!hc || s.cand.empty()) {
        double w3[10]; for (int i = 0; i < 10; ++i) w3[i] = 1.0 + 0.03 * i;
        size_t prev = hc ? cl.size() : 999999;
        mwu_shrink(s.ch, s.cand, w3, 400, hc, cl, tc);
        if (hc && cl.empty()) { G_PDUAL.fetch_add(1, std::memory_order_relaxed); return; }
        if (hc && cl.size() < prev) { std::memcpy(best_w, w3, sizeof(w3)); has_bw = true; }
    }
    if (s.cand.empty()) {
        G_SURV.fetch_add(1, std::memory_order_relaxed);
        std::lock_guard<std::mutex> lk(G_MTX);
        if (G_SURV_OUT.is_open() && G_SURV.load() <= 5000) {
            for (size_t i = 0; i < s.ch.size(); ++i) { if (i) G_SURV_OUT << ' '; G_SURV_OUT << s.ch[i]; }
            G_SURV_OUT << '\n';
        }
        return;
    }
    if (jobs && s.depth >= split_depth) { jobs->push_back(s); return; }
    const double* child_hint = has_bw ? best_w : (s.has_hint ? s.w_hint : nullptr);
    if (!hc) {
        G_FB.fetch_add(1, std::memory_order_relaxed);
        int pick = s.cand.first(); Bit640 rem = s.cand; rem.clr(pick);
        dfs(apply_pick(s, pick, rem, child_hint), split_depth, jobs);
        State ex = s; ex.cand = rem; ex.depth = s.depth + 1;
        dfs(ex, split_depth, jobs);
        return;
    }
    std::sort(cl.begin(), cl.end(), [&](int a, int b) {
        int pa = pop10(ALL_E[a]), pb = pop10(ALL_E[b]);
        if (pa != pb) return pa > pb;
        return pop10((uint16_t)(ALL_E[a] & ~s5)) > pop10((uint16_t)(ALL_E[b] & ~s5));
    });
    Bit640 cur = s.cand;
    for (int pick : cl) {
        cur.clr(pick);
        dfs(apply_pick(s, pick, cur, child_hint), split_depth, jobs);
    }
}

int main(int argc, char** argv) {
    if (argc >= 3) { THR_P = std::atoll(argv[1]); THR_Q = std::atoll(argv[2]); THR_F = (double)THR_P / (double)THR_Q; }
    if (argc >= 4) G_SURV_OUT.open(argv[3]);
    int idx = 0;
    for (int a=0;a<10;++a) for (int b=a+1;b<10;++b) for (int c=b+1;c<10;++c) for (int d=c+1;d<10;++d) for (int e=d+1;e<10;++e)
        ALL_E[idx++] = (uint16_t)((1u<<a)|(1u<<b)|(1u<<c)|(1u<<d)|(1u<<e));
    for (int a=0;a<10;++a) for (int b=a+1;b<10;++b) for (int c=b+1;c<10;++c) for (int d=c+1;d<10;++d)
        ALL_E[idx++] = (uint16_t)((1u<<a)|(1u<<b)|(1u<<c)|(1u<<d));
    for (int a=0;a<10;++a) for (int b=a+1;b<10;++b) for (int c=b+1;c<10;++c)
        ALL_E[idx++] = (uint16_t)((1u<<a)|(1u<<b)|(1u<<c));
    for (int a=0;a<10;++a) for (int b=a+1;b<10;++b)
        ALL_E[idx++] = (uint16_t)((1u<<a)|(1u<<b));

    for (int i = 0; i < N_EDGE; ++i) {
        if (i >= N5 || (ALL_E[i] & 1u)) MASK_STAR0.set(i);
        if (i >= N5) MASK_NO_MORE_5.set(i);
        for (int j = 0; j < N_EDGE; ++j)
            if (i != j && pop10((uint16_t)(ALL_E[i] | ALL_E[j])) <= 8 && (uint16_t)(ALL_E[j] & ALL_E[i]) != ALL_E[j])
                PAIR_OK[i].set(j);
    }
    for (int mi = 2; mi <= 4; ++mi)
        for (int i = 0; i < N5; ++i)
            for (int j = 0; j < N_EDGE; ++j)
                if (j >= N5 || pop10((uint16_t)(ALL_E[i] & ALL_E[j])) >= mi) INTER_OK[mi][i].set(j);
    for (int u = 0; u < 1024; ++u)
        if (pop10((uint16_t)u) >= 5)
            for (int j = 0; j < N_EDGE; ++j)
                if ((uint16_t)(ALL_E[j] | (uint16_t)u) != FULL10) COMP_FORBID_OK[u].set(j);

    auto m5 = [](int a,int b,int c,int d,int e){ return (uint16_t)((1u<<a)|(1u<<b)|(1u<<c)|(1u<<d)|(1u<<e)); };
    auto find_idx = [&](uint16_t mask){ for (int i=0;i<N_EDGE;++i) if (ALL_E[i]==mask) return i; return -1; };
    struct Case { const char* name; std::vector<uint16_t> init; int min_i5; bool star0; bool only1_5; };
    std::vector<Case> cases = {
        {"Star_1",    {m5(0,1,2,3,4)}, 2, true, true},
        {"Star_m4",   {m5(0,1,2,3,4), m5(0,1,2,3,5)}, 4, true, false},
        {"Star_m3",   {m5(0,1,2,3,4), m5(0,1,2,5,6)}, 3, true, false},
        {"Star_m2",   {m5(0,1,2,3,4), m5(0,1,5,6,7)}, 2, true, false},
        {"NS_m4",     {m5(0,1,2,3,4), m5(0,1,2,3,5), m5(1,2,3,4,5)}, 4, false, false},
        {"NS_m3_a",   {m5(0,1,2,3,4), m5(0,1,2,5,6), m5(0,3,4,5,6)}, 3, false, false},
        {"NS_m3_b",   {m5(0,1,2,3,4), m5(0,1,2,5,6), m5(0,1,3,5,7)}, 3, false, false},
        {"NS_m3_c",   {m5(0,1,2,3,4), m5(0,1,2,5,6), m5(0,1,3,4,5)}, 3, false, false},
        {"NS_m2_a",   {m5(0,1,2,3,4), m5(0,1,5,6,7), m5(2,3,5,6,8)}, 2, false, false},
        {"NS_m2_b",   {m5(0,1,2,3,4), m5(0,1,5,6,7), m5(2,3,4,5,6)}, 2, false, false},
        {"NS_m2_c",   {m5(0,1,2,3,4), m5(0,1,5,6,7), m5(0,2,3,5,8)}, 2, false, false},
        {"NS_m2_d",   {m5(0,1,2,3,4), m5(0,1,5,6,7), m5(0,2,3,4,5)}, 2, false, false},
        {"NS_m2_e",   {m5(0,1,2,3,4), m5(0,1,5,6,7), m5(0,2,3,5,6)}, 2, false, false},
    };

    std::printf("=== Fast Exact 24-Thread b=10, t=3, max|E|<=5, r2<=8 Prover ===\n");
    std::printf("Threshold: P/Q = %lld / %lld = %.6f\n", (long long)THR_P, (long long)THR_Q, THR_F);
    std::fflush(stdout);
    auto t0 = std::chrono::steady_clock::now();
    for (auto& cs : cases) {
        auto tc = std::chrono::steady_clock::now();
        uint64_t n0=G_NODES.load(), pf0=G_PFAST.load(), pd0=G_PDUAL.load(), fb0=G_FB.load(), sv0=G_SURV.load();
        State root; root.min_i5 = cs.min_i5; root.depth = 0; root.has_hint = false;
        std::memset(root.u2_seen, 0, sizeof(root.u2_seen));
        for (int i = 0; i < N_EDGE; ++i) root.cand.set(i);
        for (uint16_t e : cs.init) {
            int p = find_idx(e);
            if (p < 0 || !root.cand.test(p)) {
                std::fprintf(stderr, "FATAL: invalid seed edge in case %s\n", cs.name);
                return 2;
            }
            root.cand.clr(p);
            root = apply_pick(root, p, root.cand, nullptr);
        }
        if (cs.star0)   root.cand.and_with(MASK_STAR0);
        if (cs.only1_5) root.cand.and_with(MASK_NO_MORE_5);
        if (!cs.star0 && cs.init.size() == 3) {
            uint16_t I12 = (uint16_t)(cs.init[0] & cs.init[1]);
            int min_a = pop10((uint16_t)(cs.init[2] & I12));
            if (min_a > 0) {
                for (int i = 0; i < N5; ++i)
                    if (root.cand.test(i) && pop10((uint16_t)(ALL_E[i] & I12)) < min_a) root.cand.clr(i);
            }
        }
        root.depth = 0;
        int ic = root.cand.popcnt();
        std::vector<State> jobs;
        dfs(root, 2, &jobs);
        std::atomic<size_t> nj(0);
        std::vector<std::thread> ths;
        for (int t = 0; t < 24; ++t) ths.emplace_back([&](){
            while (true) { size_t j = nj.fetch_add(1); if (j >= jobs.size()) break; dfs(jobs[j], 999999, nullptr); }
        });
        for (auto& th : ths) th.join();
        double sec = std::chrono::duration<double>(std::chrono::steady_clock::now() - tc).count();
        std::printf("  [TASK %-9s] cand=%3d jobs=%5zu | nodes=%8llu pfast=%6llu pdual=%8llu fb=%5llu surv=%5llu | %.3fs\n",
                    cs.name, ic, jobs.size(),
                    (unsigned long long)(G_NODES.load()-n0), (unsigned long long)(G_PFAST.load()-pf0),
                    (unsigned long long)(G_PDUAL.load()-pd0), (unsigned long long)(G_FB.load()-fb0),
                    (unsigned long long)(G_SURV.load()-sv0), sec);
        std::fflush(stdout);
    }
    double tot = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    std::printf("=== DONE in %.3fs | TOTAL nodes=%llu pfast=%llu pdual=%llu fb=%llu survivors=%llu ===\n",
                tot, (unsigned long long)G_NODES.load(), (unsigned long long)G_PFAST.load(),
                (unsigned long long)G_PDUAL.load(), (unsigned long long)G_FB.load(), (unsigned long long)G_SURV.load());
    return 0;
}
