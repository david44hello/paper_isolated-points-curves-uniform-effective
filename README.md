# Rank-Free Uniform Boundedness and Explicit Effective Heights in Every Degree — Lean 4 Formalization of Core Algebraic, Spectral, and Singularity Engines

Author: Dave Goel
ORCID: [0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943)

Lean `v4.35.0` formalization of three standalone algebraic, spectral, and singularity engines (plus supporting companion engines) from *Rank-Free Uniform Boundedness and Explicit Effective Heights in Every Degree: Isolated Points on Curves, Symmetric-Power Mordell–Lang, and Bombieri–Lang* (`v1.10`, Zenodo Concept DOI `10.5281/zenodo.24997087`, `v1.10` DOI `10.5281/zenodo.25012219`, Hexagon `2612.00905`).

## Scope & Headline Palomar Targets (`lean/RegistryChallenge.lean`)

All proofs in `lean/IsolatedPoints085/` and `lean/RegistrySolution.lean` compile with zero `sorry` and zero custom Lean axioms on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`); `lean/RegistryChallenge.lean` is statement-side Comparator scaffolding holding the 3 deliberate `sorry` placeholders:

1. `IsolatedPoints085Registry.lem_2_2_chart_cutout_weight` (**Lemma 2.2, Part 2(b)**, conditional on Brill's equations `hBrill`): over an algebraically closed field `K` of characteristic `0`, if `X ⊆ ℙ^N` is cut out by homogeneous polynomials of degree `≤ σ`, then on every Vandermonde affine chart `U_m` (identified with `V_0` via `Sym^d(g_m)`), the image of `Sym^d X` is cut out in total degree `≤ max(d + 1, dσ)` given Brill's equations (`hBrill`: `Split_d(ℙ^N) ∩ V_0` cut out in degree `≤ d + 1`; Brill 1893, Gordan 1894, GKZ 1994 Ch. 4 §2.H Thm 2.12, Briand 2010 Thm 1).
2. `IsolatedPoints085Registry.lem_4_4_spectral_descent` (**Lemma 4.4(2)**, unconditional): for orthogonal projections `π_1, …, π_s` on a finite-dimensional real inner product space `V`, `d_1 ≥ 0`, and `Ψ = d_1 ∑ π_i` whose eigenvalues are roots of a monic integer polynomial `q ∈ ℤ[X]` splitting into `deg q` real roots in `(0, s d_1]`, the bounds `‖π_i x‖ ≤ U` imply `‖x‖² ≤ (s d_1)^(deg q) U²`.
3. `IsolatedPoints085Registry.lem_6_1_reid_tai_stabilizer` (**Lemma 6.1(1)–(3)**, unconditional): for `τ ∈ S_d` acting on `(ℂ^m)^d` by permuting the `d` summands, the fixed space has dimension `mc` (codimension `≥ 2` for `m ≥ 2, τ ≠ 1`, giving zero pseudo-reflections), the characteristic polynomial is `(∏_ℓ (X^ℓ - 1))^m`, the eigenvalues are `e^{2πiθ}` with normalized angles `θ ∈ [0, 1)`, the exact Reid–Tai age is `m(d - c)/2` (`≥ m/2` for `τ ≠ 1`, hence `≥ 1` for `m ≥ 2` and `> 1` for `m ≥ 3`), and `det = (sgn τ)^m` with every even power equal to `1`.

The companion library `lean/IsolatedPoints085/` (26 modules) also proves unconditionally the remaining algebraic/combinatorial pieces of Lemma 2.2(1)–(3) (Vandermonde cover, Chow injectivity, Galois rationality, coordinate count `M(N,d) = C(N+d,d) - 1`, power-sum degree bound, Newton cutout, numeric inequality), Lemma 4.2 Tate telescoping, Lemma 4.4 `|GL_{2g}(𝔽_3)| < 3^{4g²}` and spectral floor, Lemma 4.6 univariate Chow specialization, Lemma 6.1(1) tangent-level diagonal codimension `m` (`ReidTaiDiagonal.lean`), and Remark 6.5 Jacobian/combinatorial checks — plus Theorem 3.1 Step 1 conditional on `hBrill`, `hC`, and unrefereed Input A(a) (`hLang`).

**Out of formalization scope:** The paper's arithmetic-geometric theorems on curves, Jacobians, symmetric-power Mordell–Lang, heights, and higher-dimensional Bombieri–Lang (Theorems 1.1–1.4, 3.1 Steps 2–5, 4.7, 5.4–5.6, 6.3–6.4; Corollaries 3.2–3.3, 4.8) rest on external literature results (Inputs A–D) and scheme/Jacobian/height theory absent from Mathlib and are NOT formalized in Lean.

## What is in this repository

- `lean/` — Lean 4.35.0 project (`IsolatedPoints085`, `RegistryChallenge`, `RegistrySolution`, `comparator.json`, `formalization.yaml`, `PrintAxioms.lean`, verification scripts, claim maps, and proof guide).
- `.github/workflows/palomar-preflight.yml` — Palomar mechanical preflight workflow pinned to `PalomarSubmission` `e54accd4d2753bddebc7a485cad6f6ca73ec6df5`.
- `LICENSE`, `NOTICE` — Apache License 2.0.

## Quick Start

```bash
cd lean
bash scripts/check.sh          # full build, source scan, and CLAIM_MAP axiom audit
lake env lean PrintAxioms.lean # #check and #print axioms for the 3 headline targets
```

See [`lean/WHAT_TO_READ.md`](lean/WHAT_TO_READ.md), [`lean/CLAIM_MAP.tsv`](lean/CLAIM_MAP.tsv), and [`lean/AUDIT_NOTES.md`](lean/AUDIT_NOTES.md).

## License

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see [`LICENSE`](LICENSE) and [`NOTICE`](NOTICE).
