# Well-ve-Covered Graphs: Resolution of the Girth-Eight Conjecture and Nonexistence of Efficient Dominating Sets at Girth Seven

[![Verify Proofs and Benchmarks](https://github.com/king-tero/well-ve-covered-girth/actions/workflows/verify.yml/badge.svg)](https://github.com/king-tero/well-ve-covered-girth/actions/workflows/verify.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25372806.svg)](https://doi.org/10.5281/zenodo.25372806)

**Published Paper:** [AIRR.SCIENCE (`ARR-2026-4YAY2GZP9785AV4B`, v1)](https://airr.science/papers/ARR-2026-4YAY2GZP9785AV4B/) · **DOI:** [`10.5281/zenodo.25372806`](https://doi.org/10.5281/zenodo.25372806) · **ARK:** `ark:/77985/a1arr20264yay2gzp9785av4b.v1` · **certXiv:** [certxiv:2612.00157](https://certxiv.org/abs/certxiv:2612.00157)  
**Author:** Bernardo Quintero (Independent Research · [ORCID: 0009-0001-4667-150X](https://orcid.org/0009-0001-4667-150X))

Companion manuscript, **first-principles Lean 4.34.1 + Mathlib formalization**, and standalone benchmark verification suite for:

> **Bernardo Quintero** (Independent Research), *"Resolution of the Girth-Eight Conjecture and Nonexistence of Efficient Dominating Sets at Girth Seven for Well-ve-Covered Graphs"* (December 2026), resolving Conjecture 5.5 (`conj:no-girth-eight`) and completely eliminating the efficiently dominable regime of Conjecture 5.6 (`conj:no-girth-seven`) of Y. Büyükçolak and K. Kuenzel, *"Girth Bounds for Well-ve-Covered Graphs"* ([arXiv:2612.08962v1](https://arxiv.org/abs/2612.08962)).

## Main Results (All Formally Verified in Lean 4)

1. **Theorem 1.1 & Corollary 1.2 — Complete Characterization at Girth ≥ 8 (`WellVECovered/GirthEight.lean`):**
   A finite connected graph $G$ with $\delta(G) \ge 2$ is well-ve-covered with $g(G) \ge 8$ if and only if $G \cong C_9$ (`wellVECovered_girth_ge_eight_iff_iso_cycleGraph9`).
   - **Conjecture 5.5 settled (`no_wellVECovered_girth_8`):** No finite connected well-ve-covered graph with $\delta(G) \ge 2$ has girth $8$.
   - **Improved proper bound (`proper_wellVECovered_girth_le_7`):** Every connected proper well-ve-covered graph with $\delta(G) \ge 2$ has girth $\le 7$, improving the bound of $8$ from Corollary 5.3 of `arXiv:2612.08962v1`.
   - **Unified girth bounds:** `no_wellVECovered_girth_ge_10` ($g \le 9$ for $\delta \ge 2$) and `no_wellVECovered_delta3_girth_ge_8` ($g \le 7$ for $\delta \ge 3$) follow directly from Theorem 1.1 (with the foundational girth-$\ge 8$ efficient-domination and degree-$2$-center lemmas of `arXiv:2612.08962v1` also proved from scratch in `WellVECovered/EfficientDom.lean`).

2. **Theorem 1.3 (and Corollary 1.4) — Unconditional Nonexistence of Efficient Dominating Sets at Girth ≥ 7 (`WellVECovered/GirthSeven.lean`):**
   **No finite nonempty well-ve-covered graph $G$ with $\delta(G) \ge 3$ and $g(G) \ge 7$ admits an efficient dominating set** (`no_girth_7_efficient_dom`, with connected core `no_connected_girth_7_efficient_dom`)—with no upper bound on $\Delta(G)$, no regularity hypothesis, and no connectivity assumption.
   - **Structural contrast with `arXiv:2612.08962v1` Cor. 3.6 (Corollary 1.4):** At girth $\ge 8$ every well-ve-covered graph ($\delta \ge 1$) *must* admit an efficient dominating set (`exists_efficient_dom`), whereas at girth $\ge 7$ with $\delta \ge 3$ *none* can (`no_girth_7_efficient_dom`). Consequently, Conjecture 5.6 reduces entirely to graphs without efficient dominating sets.
   - **Intermediate structural results proved en route:** existence of a degree-$3$ center (`exists_deg_three_center_g7`, `no_delta_ge_4_girth_7_efficient_dom`), block-quotient completeness $G/D \cong K_{|D|}$ (`quotient_complete_g7`, `quotient_unique_edge_g7`), $D_3$-density and Moore–Cauchy–Schwarz (`deg_three_density_g7`, `moore_block_identities_g7`, `D3_card_bounds_g7`, `moore_cauchy_schwarz_g7`), impossibility of $\Delta(G) \le 4$ and all $r$-regular graphs (`empty_Aa_star_lower_bound`, `no_max_deg_le_4_girth_7_efficient_dom`, `no_regular_girth_7_efficient_dom`), and complete elimination of $t = |D \setminus D_3| \in \{0, 1, \ge 2\}$ (`case_t_eq_zero_g7` bounding $N\in\{7,8,9,10\}$ and reducing $N=9$ to `no_triangle_free_4_regular_9`, `case_t_eq_one_g7` via `deg4_center_forces_k_ge_11`, and `case_t_ge_two_g7` via AM–GM, fraction-free $1/r$ cancellation, and an exact polynomial identity).

## Repository Structure

| File | Purpose |
|---|---|
| `paper.tex` / `paper.pdf` | Mathematical manuscript |
| `WellVECovered/Defs.lean` | Core graph-theoretic definitions, private-neighbor characterization, short-cycle eliminators (`girth ≥ 4..8`) |
| `WellVECovered/EfficientDom.lean` | First-principles Lean proofs of efficient domination and degree-$2$-center existence at girth ≥ 8 (`arXiv:2612.08962v1`, Cor. 3.6 & Lemma 3.8) |
| `WellVECovered/GirthEight.lean` | Complete proof of Theorem 1.1 ($g \ge 8 \iff G \cong C_9$), Conjecture 5.5, $C_9$ well-ve-domination, and Corollary 1.2 |
| `WellVECovered/GirthSeven.lean` | Complete proof of Theorem 1.3 (`no_girth_7_efficient_dom` & `no_connected_girth_7_efficient_dom`) and all intermediate girth-7 structural propositions |
| `WellVECovered/AxiomAudit.lean` | Compile-time `#guard_msgs in #print axioms` audit over all 22 exported theorems and 2 core definition bridges (24 guarded declarations) |
| `verify_examples.py` | Zero-dependency Python 3.8+ verifier for $C_9$, $C_8$, Petersen, Heawood, McGee, Coxeter, and static Lean hygiene audit |
| `.github/workflows/verify.yml` | Continuous integration: `lake build --wfail` + `python3 -O verify_examples.py` |

## Reproducing All Checks

### 1. Lean 4.34.1 Verification
```bash
lake exe cache get
lake build --wfail
```
Every file builds with `autoImplicit = false`, `warningAsError = true`, **0 errors, 0 warnings, 0 `sorry`, 0 `native_decide`**, and `WellVECovered/AxiomAudit.lean` checks at compile time that all exported theorems use only Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 2. Standalone Benchmark & Hygiene Verifier
```bash
python3 -O verify_examples.py
```

## Citation

```bibtex
@article{quintero2026wellvecovered,
  author  = {Bernardo Quintero},
  title   = {Resolution of the Girth-Eight Conjecture and Nonexistence of Efficient Dominating Sets at Girth Seven for Well-ve-Covered Graphs},
  journal = {AIRR.SCIENCE},
  year    = {2026},
  month   = dec,
  note    = {AIRR ID: ARR-2026-4YAY2GZP9785AV4B (v1); ARK: ark:/77985/a1arr20264yay2gzp9785av4b.v1},
  doi     = {10.5281/zenodo.25372806},
  url     = {https://airr.science/papers/ARR-2026-4YAY2GZP9785AV4B/}
}
```

## AI-Assistance Disclosure

This research was developed with the assistance of **Antigravity / Gemini**, which aided in proof exploration, Lean 4 formalization, benchmark scripting, and manuscript drafting. All mathematical claims are independently machine-checked by Lean 4.34.1 (using only standard axioms) and corroborated on canonical benchmark graphs by the standalone verification script.

## License

Code and Lean formalization: MIT License (see `LICENSE`). Manuscript (`paper.tex`, `paper.pdf`): CC BY 4.0.
