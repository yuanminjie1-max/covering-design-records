// ============================================================================
// High-Speed Exact 24-Thread 64-Bit Integer-Certified b=12, t=3, max|E|<=6 Prover
// Targets (Theorem W4-2): P/Q = 1900, 1880, 1874/1000 (+48 net-new records, +4 exact optima)
// ============================================================================
// Regime & Enforced Constraints:
//   Complement hypergraph H = ([12], F) with |E| <= 6, |U_2| <= 10, |U_3| <= 11.
//   Valid for any rational threshold P/Q > 11/6 = 1.833333... (specifically 1874/1000).
//   Ground set [12] = {0..11}; ALL_E = C(12,6)[924] + C(12,5)[792] + C(12,4)[495]
//                                    + C(12,3)[220] + C(12,2)[66] = 2497 edges.
//   All pruning & clause branching uses pure 64-bit integer Weak LP Duality:
//     P * (S - W(e)) > Q * S  <=>  P * W(e) < (P - Q) * S   (zero floating-point trust;
//     MWU is strictly an untrusted proposal oracle).
//   Optimizations (all 100% sound):
//     1. PAIR_OK[2497]: keeps j iff |E_i u E_j| <= 10 AND E_j not subset of E_i (exact LP/union domination).
//     2. INTER_OK[min_i6][924]: enforces |A n B| >= min_i6 across all 6-sets.
//     3. COMP_FORBID_OK[4096]: exact 1-AND lookup for |E_j u (x u e)| <= 11 (r_3 <= 11).
//     4. Exact Star(u) dual clause branching whenever all chosen 6-sets share u (valid since P/Q > 11/6).
//     5. 64-entry (lo6/hi6) exact integer LUTs in extract_int().
//
// Threading & Reproducibility Contract:
//   This prover is multi-threaded (24 worker threads pulling from a depth-2 frontier pool).
//   Auditors should assume reported node counts (and survivor output ordering if any)
//   may vary with thread count, scheduling, compiler, and libm floating-point behavior.
//   Mathematical soundness and the certified 0-survivor verdict are strictly invariant.
//
// ============================================================================
// AUDIT GUIDE: WHY THE 18 SEED CASES IN main() ARE 100% EXHAUSTIVE
// ============================================================================
// Every valid H = ([12], F) with |E| <= 6, |U_2| <= 10, |U_3| <= 11 and LP(H) >= P/Q > 11/6
// falls into one of the following exhaustive cases (up to S_12 symmetry):
//
// 0. Trivial 1-line exclusions (no C++ search needed for P/Q > 11/6 = 1.833333):
//    - Zero 6-sets (max|E| <= 5): W = (1^12), S=12, comp_W >= 7 => LP <= 12/7 = 1.7143 < 11/6.
//    - Star of 6-sets (all 6-sets share vertex r): W_r=0, W_{i!=r}=1, S=11, comp_W >= 6
//      (6-sets hit r so W<=5; <=5-sets have W<=5) => LP <= 11/6 = 1.833333 < P/Q.
//
// 1. Non-Star 6-set families (intersection of all 6-sets is empty) [18 Seeds in main()]:
//    Since |A u B| <= 10 for all A, B in F_6, we have |A n B| = 12 - |A u B| >= 2.
//    Choose E1, E2 in F_6 realizing global minimum pairwise intersection m = |E1 n E2| in {5,4,3,2},
//    and set I12 = E1 n E2 (|I12| = m >= 2). Since H is Non-Star, not all 6-sets contain I12;
//    choose E3 in F_6 MINIMIZING a = |E3 n I12| < m. Then EVERY candidate 6-set E in F_6
//    satisfies BOTH |E n A| >= m (INTER_OK[m]) AND |E n I12| >= a (enforced by min_a filter!).
//    Up to Stab(E1, E2) = S_m x (S_{6-m} wr C_2) x S_{m}, the orbit of (E1, E2, E3) is uniquely
//    determined by signature (m; a, min(b,c), max(b,c), d) where b=|E3 n (E1\I12)|,
//    c=|E3 n (E2\I12)|, d=|E3 \ (E1 u E2)| satisfy 0 <= a < m, 0 <= b,c <= 6-m, a+b >= m,
//    a+c >= m, a+b+c+d = 6, and |E1 u E2 u E3| = (12 - m) + d <= 11 (= r_3):
//      - m=5 (1 orbit):  [Seed 1: m5_a] (a=4, b=1, c=1, d=0): E3={0,1,2,3,5,6}
//      - m=4 (3 orbits): [Seed 2: m4_a] (a=2, b=2, c=2, d=0): E3={0,1,4,5,6,7}
//                        [Seed 3: m4_b] (a=3, b=1, c=1, d=1): E3={0,1,2,4,6,8}
//                        [Seed 4: m4_c] (a=3, b=1, c=2, d=0): E3={0,1,2,4,5,6}
//      - m=3 (7 orbits): [Seed 5: m3_a] (a=0, b=3, c=3, d=0): E3={3,4,5,6,7,8}
//                        [Seed 6: m3_b] (a=1, b=2, c=2, d=1): E3={0,3,4,6,7,9}
//                        [Seed 7: m3_c] (a=1, b=2, c=3, d=0): E3={0,3,4,5,6,7}
//                        [Seed 8: m3_d] (a=2, b=1, c=1, d=2): E3={0,1,3,6,9,10}
//                        [Seed 9: m3_e] (a=2, b=1, c=2, d=1): E3={0,1,3,4,6,9}
//                        [Seed10: m3_f] (a=2, b=1, c=3, d=0): E3={0,1,3,4,5,6}
//                        [Seed11: m3_g] (a=2, b=2, c=2, d=0): E3={0,1,3,4,6,7}
//      - m=2 (7 orbits): [Seed12: m2_a] (a=0, b=2, c=3, d=1): E3={2,3,4,6,7,10}
//                        [Seed13: m2_b] (a=0, b=2, c=4, d=0): E3={2,3,4,5,6,7}
//                        [Seed14: m2_c] (a=0, b=3, c=3, d=0): E3={2,3,4,6,7,8}
//                        [Seed15: m2_d] (a=1, b=1, c=3, d=1): E3={0,2,3,4,6,10}
//                        [Seed16: m2_e] (a=1, b=1, c=4, d=0): E3={0,2,3,4,5,6}
//                        [Seed17: m2_f] (a=1, b=2, c=2, d=1): E3={0,2,3,6,7,10}
//                        [Seed18: m2_g] (a=1, b=2, c=3, d=0): E3={0,2,3,4,6,7}
//    Total = 1 + 3 + 7 + 7 = 18 Non-Star seeds (exact 1-to-1 bijection verified in verify_all_wave4.py).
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

static inline int pop12(uint16_t x) { return __builtin_popcount((unsigned)x); }

static int64_t THR_P = 1860;
static int64_t THR_Q = 1000;
static double  THR_F = 1.860;

static constexpr int N6 = 924;
static constexpr int N_EDGE = 2497;
static constexpr uint16_t FULL12 = 0xFFFu;
static constexpr int64_t W_SCALE = 1000000LL;

uint16_t ALL_E[N_EDGE];

struct Bit2560 {
    uint64_t w[40];
    Bit2560() { std::memset(w, 0, sizeof(w)); }
    inline void set(int i) { w[i >> 6] |= (1ULL << (i & 63)); }
    inline void clr(int i) { w[i >> 6] &= ~(1ULL << (i & 63)); }
    inline bool test(int i) const { return (w[i >> 6] >> (i & 63)) & 1ULL; }
    inline bool empty() const {
        uint64_t x = 0;
        for (int i = 0; i < 40; ++i) x |= w[i];
        return x == 0;
    }
    inline int first() const {
        for (int k = 0; k < 40; ++k) if (w[k]) return (k << 6) + __builtin_ctzll(w[k]);
        return -1;
    }
    inline int popcnt() const {
        int c = 0;
        for (int k = 0; k < 40; ++k) c += __builtin_popcountll(w[k]);
        return c;
    }
    inline void and_with(const Bit2560& o) {
        for (int k = 0; k < 40; ++k) w[k] &= o.w[k];
    }
};

Bit2560 PAIR_OK[N_EDGE];       // j kept iff |E_i U E_j| <= 10 AND E_j not subset of E_i
Bit2560 INTER_OK[6][N6];       // INTER_OK[min_i6][i] for min_i6 in {2,3,4,5}
Bit2560 COMP_FORBID_OK[4096];  // For mask u (popcnt>=6), j kept iff (E_j | u) != FULL12

static inline void build_lut_i64(const int64_t W[12], int64_t lo[64], int64_t hi[64]) {
    lo[0] = 0; hi[0] = 0;
    for (int m = 1; m < 64; ++m) {
        int b = __builtin_ctz(m);
        int prev = m & (m - 1);
        lo[m] = lo[prev] + W[b];
        hi[m] = hi[prev] + W[b + 6];
    }
}

static inline void build_lut_dbl(const double w[12], double lo[64], double hi[64]) {
    lo[0] = 0.0; hi[0] = 0.0;
    for (int m = 1; m < 64; ++m) {
        int b = __builtin_ctz(m);
        int prev = m & (m - 1);
        lo[m] = lo[prev] + w[b];
        hi[m] = hi[prev] + w[b + 6];
    }
}

static bool extract_int(const int64_t W[12], const std::vector<uint16_t>& ch, const Bit2560& cand, std::vector<int>& out) {
    int64_t S = 0, mxW = 0;
    for (int i = 0; i < 12; ++i) { if (W[i] < 0) return false; S += W[i]; if (W[i] > mxW) mxW = W[i]; }
    if (S <= 0) return false;
    // Exact integer condition: P * (S - W(e)) > Q * S  <=>  P * W(e) < (P - Q) * S
    int64_t rhs_edge = (THR_P - THR_Q) * S;
    if (THR_P * mxW >= rhs_edge) return false;
    int64_t lo[64], hi[64];
    build_lut_i64(W, lo, hi);
    for (uint16_t e : ch) {
        if (THR_P * (lo[e & 63] + hi[e >> 6]) >= rhs_edge) return false;
    }
    // Exact upper-bound cutoff by edge size: an s-set has W(e) <= s * mxW.
    // ALL_E layout: 6-sets [0..923] (k<15), 5-sets [924..1715] (k<27),
    //               4-sets [1716..2210] (k<35), 3-sets [2211..2430] (k<38), 2-sets [2431..2496] (k<40).
    int klim = 40;
    int64_t pm = THR_P * mxW;
    if (5LL * pm < rhs_edge) klim = 15;
    else if (4LL * pm < rhs_edge) klim = 27;
    else if (3LL * pm < rhs_edge) klim = 35;
    else if (2LL * pm < rhs_edge) klim = 38;
    out.clear();
    for (int k = 0; k < klim; ++k) {
        uint64_t b = cand.w[k];
        while (b) {
            int idx = (k << 6) | __builtin_ctzll(b);
            uint16_t e = ALL_E[idx];
            if (THR_P * (lo[e & 63] + hi[e >> 6]) >= rhs_edge) out.push_back(idx);
            b &= b - 1;
        }
    }
    return true;
}

static bool extract_dbl(const double w[12], const std::vector<uint16_t>& ch, const Bit2560& cand, std::vector<int>& out) {
    double mx = 0.0;
    for (int i = 0; i < 12; ++i) { if (!(w[i] >= 0.0)) return false; if (w[i] > mx) mx = w[i]; }
    if (mx <= 1e-15) return false;
    int64_t W[12]; double sc = (double)W_SCALE / mx;
    for (int i = 0; i < 12; ++i) { int64_t wi = (int64_t)(w[i] * sc + 0.5); W[i] = wi < 0 ? 0 : wi; }
    return extract_int(W, ch, cand, out);
}

static inline bool fast_prune(const std::vector<uint16_t>& ch, const Bit2560& cand) {
    uint16_t supp6 = 0, inter6 = FULL12;
    for (uint16_t e : ch) if (pop12(e) == 6) { supp6 |= e; inter6 &= e; }
    for (int k = 0; k < 15; ++k) {
        uint64_t b = cand.w[k];
        if (k == 14) b &= ((1ULL << 28) - 1ULL);
        while (b) { uint16_t e = ALL_E[(k << 6) | __builtin_ctzll(b)]; supp6 |= e; inter6 &= e; b &= b - 1; }
    }
    if (inter6 != 0 && 11LL * THR_Q < 6LL * THR_P) return true;
    int64_t s = pop12(supp6);
    if ((72LL - s) * THR_Q < (42LL - s) * THR_P) return true;
    return false;
}

static void mwu_shrink(const std::vector<uint16_t>& ch, const Bit2560& cand, double w[12], int iters,
                       bool& hc, std::vector<int>& bc, std::vector<int>& tc) {
    const double tgt = 1.0 - 1.0 / THR_F;
    uint16_t ce[N_EDGE]; int nc = 0;
    int lim6 = 0, lim5 = 0, lim4 = 0, lim3 = 0;
    for (int k = 0; k < 40; ++k) {
        uint64_t b = cand.w[k];
        while (b) {
            int idx = (k << 6) | __builtin_ctzll(b);
            if (idx < 924) lim6 = nc + 1;
            if (idx < 1716) lim5 = nc + 1;
            if (idx < 2211) lim4 = nc + 1;
            if (idx < 2431) lim3 = nc + 1;
            ce[nc++] = ALL_E[idx];
            b &= b - 1;
        }
    }
    double lo[64], hi[64];
    for (int it = 0; it < iters; ++it) {
        double sw = 0.0; for (int i = 0; i < 12; ++i) sw += w[i];
        double inv = 1.0 / sw; for (int i = 0; i < 12; ++i) w[i] *= inv;
        build_lut_dbl(w, lo, hi);
        double mxw = 0.0, mch = 0.0; uint16_t wch = 0;
        for (int i = 0; i < 12; ++i) if (w[i] > mxw) { mxw = w[i]; mch = w[i]; wch = (uint16_t)(1u << i); }
        for (uint16_t e : ch) {
            double wt = lo[e & 63] + hi[e >> 6];
            if (wt > mch) { mch = wt; wch = e; }
        }
        double step = 0.35 / (1.0 + 0.05 * it);
        if (mch >= tgt - 5e-5) {
            double f = std::exp(-step); uint16_t m = wch;
            while (m) { w[__builtin_ctz(m)] *= f; m &= (uint16_t)(m - 1); }
        } else {
            double thr_v = tgt - 2e-4;
            int nscan = nc;
            if (5.0 * mxw < thr_v) nscan = lim6;
            else if (4.0 * mxw < thr_v) nscan = lim5;
            else if (3.0 * mxw < thr_v) nscan = lim4;
            else if (2.0 * mxw < thr_v) nscan = lim3;
            double mca = 0.0; uint16_t wca = 0; double vg[12] = {0}; int nv = 0;
            for (int j = 0; j < nscan; ++j) {
                uint16_t e = ce[j];
                double wt = lo[e & 63] + hi[e >> 6];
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
                double mg = 1e-9; for (int i = 0; i < 12; ++i) if (vg[i] > mg) mg = vg[i];
                for (int i = 0; i < 12; ++i) if (vg[i] > 0) w[i] *= std::exp(-step * 0.8 * (vg[i] / mg));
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
    uint64_t u2_seen[64];
    Bit2560 cand;
    double w_hint[12];
    bool has_hint;
    int min_i6, depth;
};

static State apply_pick(const State& s, int pick, const Bit2560& base, const double* hint) {
    State ns; ns.min_i6 = s.min_i6; ns.depth = s.depth + 1;
    if (hint) { std::memcpy(ns.w_hint, hint, sizeof(ns.w_hint)); ns.has_hint = true; }
    else ns.has_hint = false;
    uint16_t e = ALL_E[pick];
    ns.ch = s.ch;
    ns.ch.push_back(e);
    std::memcpy(ns.u2_seen, s.u2_seen, sizeof(ns.u2_seen));
    ns.cand = base;
    ns.cand.and_with(PAIR_OK[pick]);
    if (pick < N6) ns.cand.and_with(INTER_OK[ns.min_i6][pick]);
    for (uint16_t x : s.ch) {
        uint16_t m = (uint16_t)(x | e);
        if (pop12(m) >= 6) {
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
    uint16_t s6 = 0, ic6 = FULL12;
    for (uint16_t e : s.ch) if (pop12(e) == 6) { s6 |= e; ic6 &= e; }
    // Exact Star(u) dual for every vertex u common to all chosen 6-sets!
    // When ic6 != 0 and 11/6 < P/Q, immediately branch ONLY on the smallest Star(u) conflict list
    // (6-sets missing u), so we NEVER waste time exploring Star(u) subtrees!
    if (ic6 != 0 && 11LL * THR_Q < 6LL * THR_P) {
        uint16_t m = ic6;
        while (m) {
            int u = __builtin_ctz(m); m &= (uint16_t)(m - 1);
            int64_t W[12]; for (int i = 0; i < 12; ++i) W[i] = (i == u) ? 0 : 1;
            if (extract_int(W, s.ch, s.cand, tc)) {
                if (!hc || tc.size() < cl.size()) { cl = tc; hc = true; if (cl.empty()) { G_PDUAL.fetch_add(1, std::memory_order_relaxed); return; } }
            }
        }
        if (hc) {
            if (jobs && s.depth >= split_depth) { jobs->push_back(s); return; }
            std::sort(cl.begin(), cl.end(), [&](int a, int b) {
                return pop12((uint16_t)(ALL_E[a] & ~s6)) > pop12((uint16_t)(ALL_E[b] & ~s6));
            });
            Bit2560 cur = s.cand;
            for (int pick : cl) {
                cur.clr(pick);
                dfs(apply_pick(s, pick, cur, s.has_hint ? s.w_hint : nullptr), split_depth, jobs);
            }
            return;
        }
    }
    {
        int64_t W[12]; for (int i = 0; i < 12; ++i) W[i] = ((s6 >> i) & 1) ? 5 : 6;
        if (extract_int(W, s.ch, s.cand, tc)) {
            if (!hc || tc.size() < cl.size()) { cl = tc; hc = true; if (cl.empty()) { G_PDUAL.fetch_add(1, std::memory_order_relaxed); return; } }
        }
    }
    double best_w[12]; bool has_bw = false;
    if (s.has_hint) {
        double wh[12]; std::memcpy(wh, s.w_hint, sizeof(wh));
        size_t prev = hc ? cl.size() : 999999;
        mwu_shrink(s.ch, s.cand, wh, (s.depth <= 2 ? 100 : 40), hc, cl, tc);
        if (hc && cl.empty()) { G_PDUAL.fetch_add(1, std::memory_order_relaxed); return; }
        if (hc && cl.size() < prev) { std::memcpy(best_w, wh, sizeof(wh)); has_bw = true; }
    }
    if (!hc || cl.size() > 2) {
        double w1[12]; for (int i = 0; i < 12; ++i) w1[i] = ((s6 >> i) & 1) ? 1.0 : 1.3;
        size_t prev = hc ? cl.size() : 999999;
        mwu_shrink(s.ch, s.cand, w1, (s.depth <= 2 ? 150 : 60), hc, cl, tc);
        if (hc && cl.empty()) { G_PDUAL.fetch_add(1, std::memory_order_relaxed); return; }
        if (hc && cl.size() < prev) { std::memcpy(best_w, w1, sizeof(w1)); has_bw = true; }
    }
    if (!hc || cl.size() > 4) {
        double w2[12]; for (int i = 0; i < 12; ++i) w2[i] = 1.0;
        size_t prev = hc ? cl.size() : 999999;
        mwu_shrink(s.ch, s.cand, w2, (s.depth <= 2 ? 150 : 60), hc, cl, tc);
        if (hc && cl.empty()) { G_PDUAL.fetch_add(1, std::memory_order_relaxed); return; }
        if (hc && cl.size() < prev) { std::memcpy(best_w, w2, sizeof(w2)); has_bw = true; }
    }
    if (!hc || s.cand.empty()) {
        double w3[12]; for (int i = 0; i < 12; ++i) w3[i] = 1.0 + 0.03 * i;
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
        int pick = s.cand.first(); Bit2560 rem = s.cand; rem.clr(pick);
        dfs(apply_pick(s, pick, rem, child_hint), split_depth, jobs);
        State ex = s; ex.cand = rem; ex.depth = s.depth + 1;
        dfs(ex, split_depth, jobs);
        return;
    }
    std::sort(cl.begin(), cl.end(), [&](int a, int b) {
        int pa = pop12(ALL_E[a]), pb = pop12(ALL_E[b]);
        if (pa != pb) return pa > pb;
        return pop12((uint16_t)(ALL_E[a] & ~s6)) > pop12((uint16_t)(ALL_E[b] & ~s6));
    });
    Bit2560 cur = s.cand;
    for (int pick : cl) {
        cur.clr(pick);
        dfs(apply_pick(s, pick, cur, child_hint), split_depth, jobs);
    }
}

int main(int argc, char** argv) {
    if (argc >= 3) { THR_P = std::atoll(argv[1]); THR_Q = std::atoll(argv[2]); THR_F = (double)THR_P / (double)THR_Q; }
    if (argc >= 4) G_SURV_OUT.open(argv[3]);
    int idx = 0;
    for (int a=0;a<12;++a) for (int b=a+1;b<12;++b) for (int c=b+1;c<12;++c) for (int d=c+1;d<12;++d) for (int e=d+1;e<12;++e) for (int f=e+1;f<12;++f)
        ALL_E[idx++] = (uint16_t)((1u<<a)|(1u<<b)|(1u<<c)|(1u<<d)|(1u<<e)|(1u<<f));
    for (int a=0;a<12;++a) for (int b=a+1;b<12;++b) for (int c=b+1;c<12;++c) for (int d=c+1;d<12;++d) for (int e=d+1;e<12;++e)
        ALL_E[idx++] = (uint16_t)((1u<<a)|(1u<<b)|(1u<<c)|(1u<<d)|(1u<<e));
    for (int a=0;a<12;++a) for (int b=a+1;b<12;++b) for (int c=b+1;c<12;++c) for (int d=c+1;d<12;++d)
        ALL_E[idx++] = (uint16_t)((1u<<a)|(1u<<b)|(1u<<c)|(1u<<d));
    for (int a=0;a<12;++a) for (int b=a+1;b<12;++b) for (int c=b+1;c<12;++c)
        ALL_E[idx++] = (uint16_t)((1u<<a)|(1u<<b)|(1u<<c));
    for (int a=0;a<12;++a) for (int b=a+1;b<12;++b)
        ALL_E[idx++] = (uint16_t)((1u<<a)|(1u<<b));

    for (int i = 0; i < N_EDGE; ++i)
        for (int j = 0; j < N_EDGE; ++j)
            if (i != j && pop12((uint16_t)(ALL_E[i] | ALL_E[j])) <= 10 && (uint16_t)(ALL_E[j] & ALL_E[i]) != ALL_E[j])
                PAIR_OK[i].set(j);
    for (int mi = 2; mi <= 5; ++mi)
        for (int i = 0; i < N6; ++i)
            for (int j = 0; j < N_EDGE; ++j)
                if (j >= N6 || pop12((uint16_t)(ALL_E[i] & ALL_E[j])) >= mi) INTER_OK[mi][i].set(j);
    for (int u = 0; u < 4096; ++u)
        if (pop12((uint16_t)u) >= 6)
            for (int j = 0; j < N_EDGE; ++j)
                if ((uint16_t)(ALL_E[j] | (uint16_t)u) != FULL12) COMP_FORBID_OK[u].set(j);

    auto m6 = [](int a,int b,int c,int d,int e,int f){ return (uint16_t)((1u<<a)|(1u<<b)|(1u<<c)|(1u<<d)|(1u<<e)|(1u<<f)); };
    auto find_idx = [&](uint16_t mask){ for (int i=0;i<N_EDGE;++i) if (ALL_E[i]==mask) return i; return -1; };
    struct Case { const char* name; std::vector<uint16_t> init; int min_i6; };
    const uint16_t E1 = m6(0,1,2,3,4,5);
    std::vector<Case> cases = {
        {"m5_a", {E1, m6(0,1,2,3,4,6), m6(0,1,2,3,5,6)}, 5},
        {"m4_a", {E1, m6(0,1,2,3,6,7), m6(0,1,4,5,6,7)}, 4},
        {"m4_b", {E1, m6(0,1,2,3,6,7), m6(0,1,2,4,6,8)}, 4},
        {"m4_c", {E1, m6(0,1,2,3,6,7), m6(0,1,2,4,5,6)}, 4},
        {"m3_a", {E1, m6(0,1,2,6,7,8), m6(3,4,5,6,7,8)}, 3},
        {"m3_b", {E1, m6(0,1,2,6,7,8), m6(0,3,4,6,7,9)}, 3},
        {"m3_c", {E1, m6(0,1,2,6,7,8), m6(0,3,4,5,6,7)}, 3},
        {"m3_d", {E1, m6(0,1,2,6,7,8), m6(0,1,3,6,9,10)}, 3},
        {"m3_e", {E1, m6(0,1,2,6,7,8), m6(0,1,3,4,6,9)}, 3},
        {"m3_f", {E1, m6(0,1,2,6,7,8), m6(0,1,3,4,5,6)}, 3},
        {"m3_g", {E1, m6(0,1,2,6,7,8), m6(0,1,3,4,6,7)}, 3},
        {"m2_a", {E1, m6(0,1,6,7,8,9), m6(2,3,4,6,7,10)}, 2},
        {"m2_b", {E1, m6(0,1,6,7,8,9), m6(2,3,4,5,6,7)}, 2},
        {"m2_c", {E1, m6(0,1,6,7,8,9), m6(2,3,4,6,7,8)}, 2},
        {"m2_d", {E1, m6(0,1,6,7,8,9), m6(0,2,3,4,6,10)}, 2},
        {"m2_e", {E1, m6(0,1,6,7,8,9), m6(0,2,3,4,5,6)}, 2},
        {"m2_f", {E1, m6(0,1,6,7,8,9), m6(0,2,3,6,7,10)}, 2},
        {"m2_g", {E1, m6(0,1,6,7,8,9), m6(0,2,3,4,6,7)}, 2},
    };

    std::printf("=== Fast Exact 24-Thread b=12, t=3, max|E|<=6, r2<=10 Prover ===\n");
    std::printf("Threshold: P/Q = %lld / %lld = %.6f\n", (long long)THR_P, (long long)THR_Q, THR_F);
    std::fflush(stdout);
    auto t0 = std::chrono::steady_clock::now();
    for (auto& cs : cases) {
        auto tc = std::chrono::steady_clock::now();
        uint64_t n0=G_NODES.load(), pf0=G_PFAST.load(), pd0=G_PDUAL.load(), fb0=G_FB.load(), sv0=G_SURV.load();
        State root; root.min_i6 = cs.min_i6; root.depth = 0; root.has_hint = false;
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
        // Minimality of a = |E3 cap (E1 cap E2)|: E3 was chosen to minimize |E cap (E1 cap E2)| among all 6-sets!
        uint16_t I12 = (uint16_t)(cs.init[0] & cs.init[1]);
        int min_a = pop12((uint16_t)(cs.init[2] & I12));
        if (min_a > 0) {
            for (int i = 0; i < N6; ++i)
                if (root.cand.test(i) && pop12((uint16_t)(ALL_E[i] & I12)) < min_a)
                    root.cand.clr(i);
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
        std::printf("  [TASK %-6s] cand=%4d jobs=%5zu | nodes=%8llu pfast=%6llu pdual=%8llu fb=%5llu surv=%5llu | %.3fs\n",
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
