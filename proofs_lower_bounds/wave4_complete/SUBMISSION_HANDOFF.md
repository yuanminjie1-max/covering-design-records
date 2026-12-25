# Submission Handoff Notes — Wave 4 Complete Proof Bundle

This folder (`proofs_lower_bounds/wave4_complete/`) and its clean archive (`proofs_lower_bounds/lower_bound_proof_bundle_wave4_v4.zip`) are ready for archival release on GitHub, Zenodo, and Cairn Commons.

## Relationship to Prior Releases
- **Zero Modification of Prior Bundles**: `proofs_lower_bounds/b11_t4/` (v1), `proofs_lower_bounds/wave2_complete/` (v2, 62 cells / 14 exact optima), and `proofs_lower_bounds/wave3_complete/` (v3, 31 cells / 6 exact optima) remain completely untouched, and zero tracked repository files were modified.
- **Zero Overlap**: Every single one of the **126 cells** in `results_table.tsv` is strictly new beyond the union of `LJCR (2026-03-01)`, `arXiv:2610.31696` (25 settled values + full closure), `wave2_complete/`, AND `wave3_complete/`.
- **Standalone Verifiability**: `python verify_all_wave4.py` runs completely from first principles (~5s) both inside this repository (recomputing full LJCR + arXiv + Wave 2 + Wave 3 closure) and when extracted standalone outside the repository.

## Suggested Release Title & Summary
- **Title**: Machine-Certified Lower Bounds and Exact Covering Numbers Across All Dimensions $t \in \{3,4,5,6,7,8\}$ (Wave 4: 126 New Records, 22 New Exact Optima; Cumulative 219 Records, 42 Exact Optima)
- **Key Highlights**:
  - **22 Brand-New Exact Optima**:
    - 17 at $b=10, t=3$ (Theorem W4-1 @ $1699/1000$, including 30-year-old 1996 open $C(19,11,3)=11$),
    - 4 at $b=12, t=3$ (Theorem W4-2 @ $1874/1000$: $C(30,16,3)=13, C(34,18,3)=13, C(45,24,3)=13, C(47,25,3)=13$),
    - 1 at $t=7$ (Theorem W4-3: 17-year-old 2009 open $C(29,24,7)=15$, breaking past the fractional LP ceiling via odd-degree parity & exact slot-packing DP).
  - **86 Multi-Jumps ($\ge +2$)** across $t = 4..8$, up to $+21$ on $C(41,24,8): 224 \to 245$ and $+20$ on $C(43,25,8): 228 \to 248$.
  - **New Infinite Lower-Bound Families**: $C(7m,4m,3)\ge 11$, $C(12m,7m,3)\ge 11$, $C(17m,10m,3)\ge 11$, $C(15m,8m,3)\ge 13$, $C(17m,9m,3)\ge 13$, $C(47m,25m,3)\ge 13$ ($\forall m \ge 2$).
  - **100% Self-Contained Verification**: `python verify_all_wave4.py` executes all 7 checks from first principles (exact Bron–Kerbosch sublemmas, exhaustive $S_{10}/S_{12}$ orbits, exact 64-bit integer duality logs with `fb=0, surv=0`, full $C(29,24,7)=15$ combinatorial refutation, 7 positive controls double-verified by Python + C++ `verify_cover.exe`, strict novelty recomputation, and SHA-256 manifest audit).

## Hygiene Checklist
- Zero `.exe` or binary artifacts inside `wave4_complete/` or `lower_bound_proof_bundle_wave4_v4.zip`.
- All text/code/log/JSON/TSV files normalized to UTF-8 without BOM and LF line endings.
- All 7 positive control coverings strictly 1-based, uniform block size $k$, zero duplicate blocks, independently double-verified by Python + C++ `verify_cover.exe`.
