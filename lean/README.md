# Lean 4 Formalization (`IsolatedPoints085`)

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_isolated-points-curves-uniform-effective).

This library formalizes the uniform Chow-chart cutout degree bound (**Lemma 2.2, Part 2(b)**) and supporting algebraic, spectral, and combinatorial engines of *Rank-Free Uniform Boundedness and Explicit Effective Heights in Every Degree: Isolated Points on Curves, Symmetric-Power Mordell–Lang, and Bombieri–Lang* (Dave Goel, `v1.10`). All 26 modules of `IsolatedPoints085/` and `RegistrySolution.lean` compile with zero `sorry` and zero custom Lean axioms on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`), while `RegistryChallenge.lean` is statement-side Comparator scaffolding holding the single deliberate `sorry` placeholder.

## Compared Target (`RegistryChallenge.lean` / `comparator.json`)

1. `IsolatedPoints085Registry.lem_2_2_chart_cutout_weight` (**Lemma 2.2, Part 2(b)**, conditional on Brill's equations `hBrill`): over an algebraically closed field `K` of characteristic `0`, for any family `G` of homogeneous polynomials in `K[X_0, …, X_N]` of degrees `≤ σ` cutting out `X ⊆ ℙ^N` and any `m : ℕ`, on the Vandermonde affine chart `U_m = {ℓ_m(x) = ∑_{j=0}^N m^j x_j ≠ 0}` (transported onto `V_0` via `g_m : [x_0 : x_1 : … : x_N] ↦ [ℓ_m(x) : x_1 : … : x_N]`), the affine Chow-coordinate image of `Sym^d X` is cut out set-theoretically in total degree `≤ max(d + 1, dσ)` given `hBrill` (Brill 1893; Gordan 1894; GKZ 1994 Ch. 4 §2.H Thm 2.12; Briand 2010 Thm 1).

Supporting engines in the companion library `IsolatedPoints085/` cover the remaining algebraic parts of Lemma 2.2(1)–(3), Lemma 4.2 Tate telescoping, Lemma 4.4 `|GL_{2g}(𝔽_3)|`, spectral floor, and Poincaré–Rosati descent, Lemma 4.6 univariate Chow specialization, Lemma 6.1(1)–(3) stabilizer fixed-space/spectrum/Reid–Tai age/determinant and diagonal codimension, Remark 6.5 Jacobian/combinatorial checks, and Theorem 3.1 Step 1 (given `hBrill`, `hC`, and unrefereed `hLang`). The paper's curve, Jacobian, symmetric-power Mordell–Lang, height, and higher-dimensional Bombieri–Lang theorems (Theorems 1.1–1.4, 3.1 Steps 2–5, 4.7, 5.4–5.6, 6.3–6.4; Corollaries 3.2–3.3, 4.8) depend on external results (Inputs A–D) and scheme/Jacobian/height infrastructure not yet in Mathlib and are NOT formalized.

See [`WHAT_TO_READ.md`](WHAT_TO_READ.md) for the guided tour, [`CLAIM_MAP.tsv`](CLAIM_MAP.tsv) for the item-by-item index, and [`AUDIT_NOTES.md`](AUDIT_NOTES.md) for scope and hypothesis notes.

## How to verify

Install Lean 4 via `elan` (the pinned toolchain is in `lean-toolchain`), then from `lean/` run:

```bash
bash scripts/check.sh
```

It prints:

```text
PASS Source scan and claim-map format.
...
PASS Published AUDIT.md matches the permitted axiom reports.
PASS Build, source scan and mapped declaration audit.
```

To inspect the compared headline target directly:

```bash
lake env lean PrintAxioms.lean
```

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
