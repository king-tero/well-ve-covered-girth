# Well-ve-Covered Graphs: Resolution of the Girth-Eight Conjecture and Girth-Seven Obstructions

Companion manuscript, **first-principles Lean 4.34.1 + Mathlib formalization**, and standalone benchmark verification suite for:

> **Bernardo Quintero** (Independent Research), *"Resolution of the Girth-Eight Conjecture and Structural Obstructions at Girth Seven for Well-ve-Covered Graphs"* (December 2026), resolving Conjecture 5.5 (`conj:no-girth-eight`) and establishing structural obstructions toward Conjecture 5.6 (`conj:no-girth-seven`) of Y. Büyükçolak and K. Kuenzel, *"Girth Bounds for Well-ve-Covered Graphs"* ([arXiv:2612.08962v1](https://arxiv.org/abs/2612.08962)).

## Main Results (All Formally Verified in Lean 4)

1. **Theorem 1.1 & Corollary 1.2 — Complete Characterization at Girth ≥ 8 (`WellVECovered/GirthEight.lean`):**
   A finite connected graph $G$ with $\delta(G) \ge 2$ is well-ve-covered with $g(G) \ge 8$ if and only if $G \cong C_9$ (`wellVECovered_girth_ge_eight_iff_iso_cycleGraph9`).
   - **Conjecture 5.5 settled (`no_wellVECovered_girth_8`):** No finite connected well-ve-covered graph with $\delta(G) \ge 2$ has girth $8$.
   - **Improved proper bound (`proper_wellVECovered_girth_le_7`):** Every connected proper well-ve-covered graph with $\delta(G) \ge 2$ has girth $\le 7$, improving the bound of $8$ from Corollary 5.3 of `arXiv:2612.08962v1`.
   - **Unified girth bounds:** `no_wellVECovered_girth_ge_10` ($g \le 9$ for $\delta \ge 2$) and `no_wellVECovered_delta3_girth_ge_8` ($g \le 7$ for $\delta \ge 3$) follow directly from Theorem 1.1 (with the foundational girth-$\ge 8$ efficient-domination and degree-$2$-center lemmas of `arXiv:2612.08962v1` also proved from scratch in `WellVECovered/EfficientDom.lean`).

2. **Theorem 1.3 & Corollary 1.4 — Structural Obstructions at Girth ≥ 7 under Efficient Domination (`WellVECovered/GirthSeven.lean`):**
   For every finite nonempty well-ve-covered graph $G$ with $\delta(G) \ge 3$ and $g(G) \ge 7$ admitting an efficient dominating set $D$:
   - **(a) Degree-$3$ center (`exists_deg_three_center_g7`, `no_delta_ge_4_girth_7_efficient_dom`):** $D$ contains a vertex of degree $3$; hence $\delta(G) \ge 4$ is impossible (no connectivity needed).
   - **(b) Quotient completeness (`quotient_complete_g7`, `quotient_unique_edge_g7`):** When $G$ is connected, between every two distinct blocks $C_d, C_q$ there is a unique edge, so the block quotient graph $G/D$ is complete ($K_{|D|}$).
   - **(c) $D_3$-density & Moore–Cauchy–Schwarz (`deg_three_density_g7`, `moore_cauchy_schwarz_g7`):** Every vertex in $V(G)\setminus D$ has neighbors in at least two distinct degree-$3$ blocks, and (when $G$ is connected) $|D|^2(|D|-1) \le |V(G)\setminus D|^2$.
   - **(d) No $\Delta(G) \le 4$ & No Regular Graphs (`no_max_deg_le_4_girth_7_efficient_dom`, `no_regular_girth_7_efficient_dom`):** $\Delta(G) \le 4$ is impossible (no connectivity needed); combined with (a), no finite nonempty $r$-regular well-ve-covered graph ($r \ge 3$) of girth $\ge 7$ admits an efficient dominating set.

## Repository Structure

| File | Purpose |
|---|---|
| `paper.tex` / `paper.pdf` | Mathematical manuscript |
| `WellVECovered/Defs.lean` | Core graph-theoretic definitions, private-neighbor characterization, short-cycle eliminators (`girth ≥ 4..8`) |
| `WellVECovered/EfficientDom.lean` | First-principles Lean proofs of efficient domination and degree-$2$-center existence at girth ≥ 8 (`arXiv:2612.08962v1`, Cor. 3.6 & Lemma 3.8) |
| `WellVECovered/GirthEight.lean` | Complete proof of Theorem 1.1 ($g \ge 8 \iff G \cong C_9$), Conjecture 5.5, $C_9$ well-ve-domination, and Corollary 1.2 |
| `WellVECovered/GirthSeven.lean` | Complete proof of Theorem 1.3(a)–(d) and Corollary 1.4 (nonexistence of $r$-regular well-ve-covered graphs of girth ≥ 7 with efficient domination for all $r \ge 3$) |
| `WellVECovered/AxiomAudit.lean` | Compile-time `#guard_msgs in #print axioms` audit over all 21 exported theorems and core definition bridges |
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

## AI-Assistance Disclosure

This research was developed with the assistance of **Antigravity / Gemini**, which aided in proof exploration, Lean 4 formalization, benchmark scripting, and manuscript drafting. All mathematical claims are independently machine-checked by Lean 4.34.1 (using only standard axioms) and corroborated on canonical benchmark graphs by the standalone verification script.

## License

Code and Lean formalization: MIT License (see `LICENSE`). Manuscript (`paper.tex`, `paper.pdf`): CC BY 4.0.
