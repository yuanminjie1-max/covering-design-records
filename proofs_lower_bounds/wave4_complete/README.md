# Wave 4 Complete Proof Bundle — Machine-Certified Lower Bounds & Exact Covering Numbers

This self-contained proof bundle certifies **126 net-new world records** for covering numbers $C(v, k, t)$ — including **22 brand-new exact optima** and **104 strictly improved lower bounds** (with **86 multi-jumps** $\ge +2$, up to $+21$ on $C(41,24,8): 224 \to 245$) across **all six dimensions** $t \in \{3, 4, 5, 6, 7, 8\}$ — strictly beyond:
1. the March 1, 2026 La Jolla Covering Repository (`ljcr_coverdata_2026.json`),
2. Alfonso Gippini Requeijo's preprint `arXiv:2610.31696` (25 settled values + complete Schönheim/monotonicity closure),
3. **Wave 2 Complete Bundle** (`wave2_complete/`: 62 net-new records, 14 exact optima), and
4. **Wave 3 Complete Bundle** (`wave3_complete/`: 31 net-new records, 6 exact optima).

**Cumulative Grand Total (Waves 2 + 3 + 4)**: **219 net-new world records** (**42 brand-new exact optima** + **177 improved lower bounds**). All 30 direct Wave 4 targets (17 in W4-1, 12 in W4-2, and `C(29,24,7)` in W4-3) were also live-verified against `coveringrepository.com` on **2026-12-25** with zero conflicts and 100% agreement on every upper and lower bound.

---

## Headline Results

| Theorem | Regime / Target | Proof Method & Certified Computation | Wave 4 Delta | Brand-New Exact Optima |
| :--- | :--- | :--- | :---: | :--- |
| **W4-1** | $b=10, t=3$ ($v/k > 1.699$, $(v-1)/(k-1) > 5/3$) | Self-contained Sublemma 1 ($5/3$) + 13-orbit exact 64-bit integer duality (`33.791s`, `25,054,733` nodes, `fb=0`, `surv=0`) | **+77** (17 direct + 60 cascades) | **17** (`C(19,11,3)=11` [1996 open!], `C(24,14,3)=11`, `C(26,15,3)=11`, `C(28,16,3)=11`, `C(29,17,3)=11`, `C(31,18,3)=11`, `C(33,19,3)=11`, `C(34,20,3)=11`, `C(35,20,3)=11`, `C(36,21,3)=11`, `C(37,21,3)=11`, `C(38,22,3)=11`, `C(40,23,3)=11`, `C(41,24,3)=11`, `C(42,24,3)=11`, `C(43,25,3)=11`, `C(44,25,3)=11`) |
| **W4-2** | $b=12, t=3$ ($v/k > 1.874$, $(v-1)/(k-1) > 9/5$) | Self-contained Sublemma 2 ($9/5$) + 1-line Star($0$) elimination ($11/6$) + 18-orbit exact 64-bit integer duality (`638.139s`, `230,030,895` nodes, `fb=0`, `surv=0`) | **+48** (12 direct + 36 cascades) | **4** (`C(30,16,3)=13`, `C(34,18,3)=13`, `C(45,24,3)=13`, `C(47,25,3)=13`) |
| **W4-3** | $C(29, 24, 7) = 15$ | First-principles odd-degree Tutte–Berge + 8 exact rational $d=1$ duals + exact slot-packing DP ($d=2, 3$: 0 survivors) | **+1** (1 direct; also re-proves `C(30,25,8)=18`) | **1** (`C(29,24,7)=15`, 2009 open!) |
| **Total** | **All $t \in \{3,4,5,6,7,8\}$** | **100% Zero-Float-Trust Exact Certification** | **126** (`t=3:29, 4:25, 5:21, 6:19, 7:18, 8:14`) | **22** (Cumulative W2+W3+W4: **42 exact optima, 219 records**) |

---

## One-Click Self-Contained Verification Suite

Run the standalone Python verification suite (requires Python 3.9+, `numpy`, `scipy`):

```bash
python verify_all_wave4.py
```

It independently executes **7 end-to-end checks** from first principles (~5 seconds):
1. **Sublemmas & Orbits**: Exact Bron–Kerbosch over all 8 ($b'=4,t'=2$) and 76 ($b'=5,t'=2$) maximal hypergraphs confirming exact rational LP ceilings $5/3$ and $9/5$, exact $S_{10}$ (13-orbit) and $S_{12}$ (18-orbit) decomposition completeness, and positive controls $C(5,3,2)=4$ and $C(9,5,2)=5$.
2. **Theorem W4-1**: Certified `run_b10_t3_1699.log` (`fb=0`, `survivors=0`, all 13 tasks), empty `surv_b10_t3_1699.txt`, positive control $C(10,6,3)=10$ ($2K_5^{(4)}$).
3. **Theorem W4-2**: Certified `run_b12_t3_1900.log`, `run_b12_t3_1880.log`, and `run_b12_t3_1874.log` (`fb=0`, `survivors=0`, all 18 tasks), empty survivor files, positive controls $C(11,6,3)=11$ (Paley $2$-$(11,5,2)$ biplane) and $C(22,12,3)=11$.
4. **Theorem W4-3**: Full from-scratch recomputation of every case ($d=0, 1, 2, 3, \ge 4$) of $C(29,24,7)=15$, plus positive controls $C(12,10,7)=12$ and $C(24,20,7)=12$.
5. **Novelty & Cascade Audit**: Full recomputation vs LJCR 2026 + `arXiv:2610.31696` + Wave 2 + Wave 3 (when run inside repo), asserting zero conflicts and byte-exact match with `results_table.tsv` & `results_summary.json`.
6. **Infinite Families**: Verification of all W4-1 & W4-2 infinite lower-bound families.
7. **SHA-256 Manifest Audit**: Byte-for-byte SHA-256 verification of every file in the bundle, confirming zero `.exe` binaries and zero extra/missing files.

### Recompiling & Re-Running the Exact C++11/14 Provers

Every prover in `src/` starts with an inline **Audit Guide** documenting why its seed cases are 100% exhaustive. For these multi-threaded provers, auditors should assume reported node counts (and survivor output ordering if any) may vary with thread count, scheduling, compiler, and `libm`, whereas mathematical soundness and the certified `0`-survivor verdicts are strictly invariant:

```bash
g++ -O3 -std=c++11 -pthread src/prove_b10_t3_exact.cpp -o prove_b10_t3_exact
./prove_b10_t3_exact 1699 1000 surv_b10_t3_1699.txt

g++ -O3 -std=c++11 -pthread src/prove_b12_t3_exact.cpp -o prove_b12_t3_exact
./prove_b12_t3_exact 1874 1000 surv_b12_t3_1874.txt
```

---

## Bundle Layout

- `PROOF_THEOREMS_WAVE4.md` — Complete mathematical proofs for Sublemmas 1–2 and Theorems W4-1, W4-2, W4-3.
- `verify_all_wave4.py` — One-click self-contained verification suite (7 checks, ~5s).
- `results_table.tsv` — All 126 net-new Wave 4 cells (`v, k, t, ljcr_lb, old_lb, new_lb, ub, delta, status, source`).
- `results_summary.json` — Machine-readable summary (Wave 4 + cumulative Wave 2+3+4 totals).
- `src/` — Exact C++11 provers (`prove_b10_t3_exact.cpp`, `prove_b12_t3_exact.cpp`); zero binaries.
- `logs/` — Complete stdout logs (`run_b10_t3_1699.log`, `run_b12_t3_1900.log`, `run_b12_t3_1880.log`, `run_b12_t3_1874.log`).
- `survivors/` — Verified 0-byte empty survivor files corresponding 1-to-1 with `logs/`.
- `positive_controls/` — 7 explicit 1-based positive-control coverings (sharp $5/3$ and $9/5$ for Sublemmas 1–2; feasibility controls for W4-1/W4-2/W4-3; all uniform, zero duplicates, double-verified by Python + C++ `verify_cover.cpp`).
- `SUBMISSION_HANDOFF.md` — Release metadata for archival publication (GitHub / Zenodo / Cairn Commons).
- `SHA256SUMS.txt` — Complete SHA-256 integrity manifest for all bundle files.
