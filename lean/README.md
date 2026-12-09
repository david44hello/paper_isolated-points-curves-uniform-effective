# Lean 4 Formalization (`IsolatedPoints085`)

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_isolated-points-curves-uniform-effective).

This library formalizes core algebraic, spectral, and singularity engines of *Rank-Free Uniform Boundedness and Explicit Effective Heights in Every Degree: Isolated Points on Curves, Symmetric-Power Mordell–Lang, and Bombieri–Lang* (Dave Goel). All 26 modules of `IsolatedPoints085/` and `RegistrySolution.lean` compile with zero `sorry` and zero custom Lean axioms on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`), while `RegistryChallenge.lean` is statement-side Comparator scaffolding holding the 3 deliberate `sorry` placeholders.

## Compared Targets (`RegistryChallenge.lean` / `comparator.json`)

1. `IsolatedPoints085Registry.lem_2_2_chart_cutout_weight` (**Lemma 2.2, Part 2(b)**, conditional on Brill's equations `hBrill`): over an algebraically closed field of characteristic `0`, on every Vandermonde chart `U_m` the image of `Sym^d X` is cut out in total degree `≤ max(d + 1, dσ)` given `hBrill` (Brill 1893; Gordan 1894; GKZ 1994 Ch. 4 §2.H Thm 2.12; Briand 2010 Thm 1).
2. `IsolatedPoints085Registry.lem_4_4_spectral_descent` (**Lemma 4.4(2)**, unconditional): Poincaré–Rosati eigenvalue descent `‖x‖² ≤ (s d_1)^(deg q) U²` for `Ψ = d_1 ∑ π_i` of orthogonal projections on a finite-dimensional real inner product space with integral spectrum in `(0, s d_1]`.
3. `IsolatedPoints085Registry.lem_6_1_reid_tai_stabilizer` (**Lemma 6.1(1)–(3)**, unconditional): for `τ ∈ S_d` permuting the `d` summands of `(ℂ^m)^d`, fixed-space dimension `mc` and zero pseudo-reflections (`m ≥ 2`), characteristic polynomial `(∏_ℓ (X^ℓ - 1))^m`, complex eigenvalues `e^{2πiθ}` (`θ ∈ [0, 1)`), exact Reid–Tai age `m(d - c)/2` (`≥ m/2` for `τ ≠ 1`, `≥ 1` for `m ≥ 2`, `> 1` for `m ≥ 3`), and determinant `(sgn τ)^m` with even powers equal to `1`.

Supporting engines in `IsolatedPoints085/` cover the remaining algebraic parts of Lemmas 2.2, 4.2, 4.4, 4.6, 6.1, Remark 6.5, and Theorem 3.1 Step 1 (given `hBrill`, `hC`, and unrefereed `hLang`). The paper's curve, Jacobian, symmetric-power Mordell–Lang, height, and higher-dimensional Bombieri–Lang theorems (Theorems 1.1–1.4, 3.1 Steps 2–5, 4.7, 5.4–5.6, 6.3–6.4; Corollaries 3.2–3.3, 4.8) depend on external results (Inputs A–D) and scheme/Jacobian/height infrastructure not yet in Mathlib and are NOT formalized.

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

To inspect the three compared headline targets directly:

```bash
lake env lean PrintAxioms.lean
```

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
