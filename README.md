# Uniform Chow-Chart Cutout Degree Bound for Symmetric Powers — Lean 4 Formalization (`IsolatedPoints085`)

Author: Dave Goel
ORCID: [0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943)

Lean `v4.35.0` formalization of the uniform Chow-chart cutout degree bound (**Lemma 2.2, Part 2(b)**) and supporting algebraic, spectral, and combinatorial companion engines from *Rank-Free Uniform Boundedness and Explicit Effective Heights in Every Degree: Isolated Points on Curves, Symmetric-Power Mordell–Lang, and Bombieri–Lang* (`v1.10`, Zenodo Concept DOI `10.5281/zenodo.24997087`, `v1.10` DOI `10.5281/zenodo.25012219`, Hexagon `2612.00905`).

## Scope & Headline Palomar Target (`lean/RegistryChallenge.lean`)

All proofs in `lean/IsolatedPoints085/` (`26` modules) and `lean/RegistrySolution.lean` compile with zero `sorry` and zero custom Lean axioms on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`); `lean/RegistryChallenge.lean` is statement-side Comparator scaffolding holding the single deliberate `sorry` placeholder:

1. `IsolatedPoints085Registry.lem_2_2_chart_cutout_weight` (**Lemma 2.2, Part 2(b)**, conditional on Brill's equations `hBrill`): over an algebraically closed field `K` of characteristic `0`, let `G` be a family of homogeneous polynomials in `K[X_0, …, X_N]` of degrees `≤ σ` cutting out `X ⊆ ℙ^N`, and let `m : ℕ`. On the Vandermonde affine chart `U_m = {ℓ_m(x) = ∑_{j=0}^N m^j x_j ≠ 0}`, transported onto `V_0` via the projective linear change of coordinates `g_m : [x_0 : x_1 : … : x_N] ↦ [ℓ_m(x) : x_1 : … : x_N]`, the affine Chow-coordinate image of `Sym^d X` (`chowCoord y'` with `y'^(r)_i = x^(r)_{i+1} / ℓ_m(x^(r))`) is cut out set-theoretically in total degree `≤ max(d + 1, dσ)` given Brill's equations (`hBrill`: `Set.range chowCoord`, the `K`-points of `Split_d(ℙ^N) ∩ V_0`, cut out in total degree `≤ d + 1`; Brill 1893, Gordan 1894, GKZ 1994 Ch. 4 §2.H Thm 2.12, Briand 2010 Thm 1).

The companion library `lean/IsolatedPoints085/` (26 modules) also proves unconditionally the remaining algebraic/combinatorial pieces of Lemma 2.2(1)–(3) (Vandermonde cover, Chow injectivity, Galois rationality, coordinate count `M(N,d) = C(N+d,d) - 1`, power-sum degree bound, Newton cutout, numeric inequality), Lemma 4.2 Tate telescoping, Lemma 4.4 `|GL_{2g}(𝔽_3)| < 3^{4g²}`, spectral floor, and Poincaré–Rosati spectral descent, Lemma 4.6 univariate Chow specialization, Lemma 6.1(1)–(3) stabilizer fixed-space/spectrum/Reid–Tai age/determinant and tangent-level diagonal codimension `m`, and Remark 6.5 Jacobian/combinatorial checks — plus Theorem 3.1 Step 1 conditional on `hBrill`, `hC`, and unrefereed Input A(a) (`hLang`).

**Out of formalization scope:** The paper's arithmetic-geometric theorems on curves, Jacobians, symmetric-power Mordell–Lang, heights, and higher-dimensional Bombieri–Lang (Theorems 1.1–1.4, 3.1 Steps 2–5, 4.7, 5.4–5.6, 6.3–6.4; Corollaries 3.2–3.3, 4.8) rest on external literature results (Inputs A–D) and scheme/Jacobian/height theory absent from Mathlib and are NOT formalized in Lean.

## What is in this repository

- `lean/` — Lean 4.35.0 project (`IsolatedPoints085`, `RegistryChallenge`, `RegistrySolution`, `comparator.json`, `formalization.yaml`, `PrintAxioms.lean`, verification scripts, claim maps, and proof guide).
- `.github/workflows/palomar-preflight.yml` — Palomar mechanical preflight workflow pinned to `PalomarSubmission` `e54accd4d2753bddebc7a485cad6f6ca73ec6df5`.
- `LICENSE`, `NOTICE` — Apache License 2.0.

## Quick Start

```bash
cd lean
bash scripts/check.sh          # full build, source scan, and CLAIM_MAP axiom audit
lake env lean PrintAxioms.lean # #check and #print axioms for the headline target
```

See [`lean/WHAT_TO_READ.md`](lean/WHAT_TO_READ.md), [`lean/CLAIM_MAP.tsv`](lean/CLAIM_MAP.tsv), and [`lean/AUDIT_NOTES.md`](lean/AUDIT_NOTES.md).

## License

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see [`LICENSE`](LICENSE) and [`NOTICE`](NOTICE).
