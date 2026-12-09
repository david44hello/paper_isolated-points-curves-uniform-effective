# What to Read — Guided Tour of `IsolatedPoints085`

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.

## 1. Honest Scope

This Lean `v4.35.0` formalization verifies the core algebraic, spectral, and singularity engines of *Rank-Free Uniform Boundedness and Explicit Effective Heights in Every Degree: Isolated Points on Curves, Symmetric-Power Mordell–Lang, and Bombieri–Lang* (Dave Goel, `v1.10`).

- **What IS verified in Lean:**
  - Three standalone Comparator targets in `RegistryChallenge.lean` / `RegistrySolution.lean` (`comparator.json`):
    1. `IsolatedPoints085Registry.lem_2_2_chart_cutout_weight` (**Lemma 2.2(2)(b)** on every Vandermonde chart `U_m`, conditional on the explicit cited hypothesis `hBrill`);
    2. `IsolatedPoints085Registry.lem_4_4_spectral_descent` (**Lemma 4.4(2)** Poincaré–Rosati spectral descent inequality, unconditional);
    3. `IsolatedPoints085Registry.lem_6_1_reid_tai_stabilizer` (**Lemma 6.1(1)–(3)** fixed-space dimension, zero pseudo-reflections, characteristic polynomial, complex eigenvalues, exact Reid–Tai age, and determinant, unconditional).
  - All 26 supporting modules of `IsolatedPoints085/` (100 theorems, zero `sorry`, zero custom Lean axioms; `#print axioms` reports only `[propext, Classical.choice, Quot.sound]`):
    - **Lemma 2.2:** Vandermonde chart cover (`VandermondeCover.lean`), coordinate count `M(N,d) = C(N+d,d) - 1` (`ChartCount.lean`), Chow-coordinate injectivity (`ChowInjective.lean`), Galois equivariance and fixed-field rationality (`ChowRational.lean`, `ChowGalois.lean`, `RationalCover.lean`), univariate and multivariate power-sum degree bounds `deg Q_β ≤ |β|` (`CutoutDegree.lean`, `PowerSumDegree.lean`), Newton power-sum cutout (`PowerSumCutout.lean`), chart cutout weight on `V_0` and all `U_m` given `hBrill` (`ChowChart.lean`, `ChartCutout.lean`, `ChartsAll.lean`), tricanonical specialization given `hBrill` and `hC` (`TricanonicalChart.lean`, `TricanonicalAll.lean`, `Numerics.lean`).
    - **Theorem 3.1, Step 1 (bridge only):** `thm_3_1_step1` and `thm_3_1_step1_cover` (`InputABridge.lean`, `Step1Cover.lean`), conditional on `hBrill` (refereed), `hC` (refereed), and `hLang` (Input A(a), **UNREFEREED** — Alpöge and an anonymous collaborator, Dec 2026).
    - **Section 4 engines:** Tate telescoping `-c₋/3 ≤ L - h₀ ≤ c₊/3` (`TateTelescoping.lean`), integral spectral floor (`SpectralFloor.lean`), Poincaré–Rosati descent inequality (`SpectralDescent.lean`), `|GL_{2g}(𝔽_3)| < 3^{4g²}` (`Numerics.lean`), and univariate Chow specialization (`ChowSpecialization.lean`).
    - **Section 6 engines:** Fixed-space dimension `mc`, zero pseudo-reflections for `m ≥ 2`, diagonal codimension `m` (`ReidTaiFixed.lean`, `ReidTaiDiagonal.lean`), permutation-matrix characteristic polynomial, eigenvalues, exact Reid–Tai age `m(d - c)/2` (`ReidTaiAge.lean`), determinant `(sgn τ)^m` (`PermDeterminant.lean`), and Remark 6.5 Jacobian rank-2 / octic smoothness / block-size / projection-center algebraic checks (`FermatSection.lean`).
- **What is NOT formalized in Lean:** Every geometric theorem about algebraic curves, Jacobians, Abel–Jacobi maps, Néron–Tate and Weil heights, symmetric-power Mordell–Lang, and higher-dimensional Bombieri–Lang (Theorems 1.1–1.4, 3.1 Steps 2–5, 4.7, 5.4–5.6, 6.3–6.4; Corollaries 3.2–3.3, 4.8; Lemmas 2.3, 4.2 rest, 4.3, 4.5, 4.6 height bound, 5.2, 5.3, 6.2). Mathlib does not yet provide Jacobians, symmetric products of projective schemes, or Néron–Tate heights; those paper-level theorems rest on the paper's deductions via cited external results (Inputs A–D).

## 2. Explicit Cited Hypotheses (Zero Custom Axioms)

No custom `axiom` appears anywhere in the repository. Cited results enter strictly as explicit named `Prop` hypotheses:

1. **`hBrill` (REFEREED — in Comparator target `lem_2_2_chart_cutout_weight` and `ChowChart`/`ChartCutout`/`ChartsAll`/`Tricanonical*`/`InputABridge`/`Step1Cover`):** Over an algebraically closed field `K` of characteristic `0`, `Split_d(ℙ^N)(K) ∩ V_0(K) = Set.range (chowCoord)` is cut out in total degree `≤ d + 1` by Brill's equations. Refereed sources: A. Brill (1893), *Ueber symmetrische Functionen von Variabelnpaaren*; P. Gordan (1894), *Das Zerfallen der Curven in gerade Linien*, Math. Ann. 45, 410–427 (`10.1007/BF01446687`); I. M. Gel'fand, M. M. Kapranov, A. V. Zelevinsky (1994), *Discriminants, Resultants, and Multidimensional Determinants*, Ch. 4, §2.H, Theorem 2.12 (`10.1007/978-0-8176-4771-1`); E. Briand (2010), *Covariants Vanishing on Totally Decomposable Forms*, Theorem 1 (`10.1007/978-3-0346-0201-3_14`).
2. **`hC` (REFEREED — companion library only, NOT in Comparator):** Any projective locus in `ℙ^{5g-6}` cut out by homogeneous polynomials of degree `≤ 3`. Applied in the paper to the tricanonical curve `|3K_C|` via Hartshorne IV.3.2, Mumford (1970) Thm 6, Mumford (1966) Lect. 14, and Saint-Donat (1972). Lean does not define curves or `|3K_C|`.
3. **`hLang` / `LangInput` (UNREFEREED — companion library only, `InputABridge.lean` & `Step1Cover.lean`, NOT in Comparator):** Specialized form of Input A(a) from Alpöge and an anonymous collaborator (Dec 2026, UNREFEREED), asserting that the `K`-points of any `X ⊆ k^M` cut out in weight `σ` lie in at most `ack 23 (σ + 1)` pieces satisfying property `P`.

## 3. Mathlib Foundations & Proof-Path Notes

The proofs build directly on standard Mathlib `v4.35.0` theorems, credited explicitly here:
- **Newton identities & Vieta:** `MvPolynomial.mul_esymm_eq_sum`, `MvPolynomial.psum_eq_mul_esymm_sub_sum`, `Multiset.prod_X_sub_X_eq_sum_esymm`, and `Multiset.prod_X_add_C_eq_sum_esymm` (`PowerSumCutout.lean`, `CutoutDegree.lean`, `ChowInjective.lean`).
- **Real spectral theorem:** `LinearMap.IsSymmetric.eigenvectorBasis`, `LinearMap.IsSymmetric.apply_eigenvectorBasis`, and `LinearMap.IsSymmetric.hasEigenvalue_eigenvalues` (`SpectralFloor.lean`, `SpectralDescent.lean`).
- **Infinite Galois theory:** `InfiniteGalois.mem_range_algebraMap_iff_fixed` (`ChowGalois.lean`).
- **Symmetric powers & permutation matrices:** `Sym.card_sym_eq_choose` (`ChartCount.lean`), `Matrix.det_permutation` and `Equiv.Perm.sign_prodCongrLeft` (`PermDeterminant.lean`), `Matrix.card_GL_field` (`Numerics.lean`), and `Complex.isPrimitiveRoot_exp` / `IsPrimitiveRoot.nthRoots_eq` with block-diagonal characteristic polynomials (`ReidTaiAge.lean`).

**Route & Form Notes:**
- **Lemma 4.4 finite-dimensional reduction:** In the paper, `V_{B^⊥} = B^⊥(K̄) ⊗_ℤ ℝ` is infinite-dimensional, while `lem_4_4_spectral_descent` is stated on an arbitrary finite-dimensional real inner product space `V`. This reduction is exact in the paper's setting because `End(B^⊥) ⊗ ℝ` has finite dimension `≤ 4g²`, so the finite-dimensional subspace `W = span_ℝ {α(P_inv) : α ∈ End(B^⊥) ⊗ ℝ} ⊆ V_{B^⊥}` contains `P_inv` and is stable under `Ψ` and every projection `π_i` (since `B ⊆ H_i` implies `H_i^⊥ ⊆ B^⊥`).
- **Lemma 2.2(1) Chow injectivity:** Instead of invoking UFD in `k[U_0, …, U_N]`, `ChowInjective.lean` evaluates at Vandermonde points `u = (1, t, …, t^{N-1})` separating the finitely many points and applies Vieta's theorem.
- **Lemma 6.1 permutation convention:** `τ ∈ S_d` acts by `v ↦ v ∘ τ` (`LinearMap.funLeft`, matching `Equiv.Perm.permMatrix K (Equiv.prodCongrLeft fun _ => τ)`), with `c = τ.partition.parts.card` counting all cycles including fixed points.
- **Remark 6.5(2)(a):** `FermatSection.lean` establishes the Jacobian rank-2 linear-independence criterion at every nonzero complex point of the hyperplane `H` (without needing `∑ z_i^{16} = 0`); scheme-theoretic smoothness and Green/Shiffman–Zaidenberg hyperbolicity are outside Lean's scope.

## 4. Verification Summary

Independent cold verification was executed from a fresh checkout of commit `948104d0a097bdd5ab95c361605c7b6194778294` (tree `7b6f2b8f4be7120790c2c2c9927cf46413e4769c`, Lean `v4.35.0`, commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`); this documentation-only closure commit updates only `lean/formalization.yaml` (`review.notes`) and this section, leaving every `.lean` source, `comparator.json`, `lakefile.toml`, `lean-toolchain`, `lake-manifest.json`, and verification script byte-identical by SHA-256.

- **Cold build & claim-map audit (`bash scripts/check.sh`):** **PASS** (`3,157` + `3,153` Lake jobs, `50` distinct declarations across `23` mapped rows, `AUDIT.md` match, clean `git status`; only the `3` expected statement-side `sorry` warnings in `RegistryChallenge.lean`).
- **Axiom audits (`PrintAxioms.lean` + full-library scan):** **PASS** — `3/3` Comparator targets and all `103/103` public theorems across `IsolatedPoints085/` and `RegistrySolution.lean` depend strictly on `[propext, Classical.choice, Quot.sound]` (`0` custom axioms, `0` errors).
- **Whole-library kernel replay (`scripts/kernel_replay.sh` `6/6`) + standalone `nanoda 0.4.32` (`7/7` kernels):** **PASS**
  - `leanchecker` olean replay: `26` modules + `1` declaration-free parent (`IsolatedPoints085`) = `27` inventoried (`318 s`, `3.0 GB` peak RSS).
  - `leanexport`: `130/130` safe names covered (`missing=0`, `0` unsafe/partial), `43,112` declaration records (`288,015,139` bytes, SHA-256 `b775fc1c2b4d601de98bdd3d79d094ad674d964826ebcd206092825d7818f3d6`), declared axioms `{propext, Quot.sound, Classical.choice}`.
  - Export checkers accepted:
    - `leanchecker --from-export` (`12c38901...`): **PASS** (`130 s`)
    - `leanchecker-paranoid --from-export` (`ca74d1e9...`): **PASS** (`178 s`)
    - `lean4lean --import` (`baaec030...`): **PASS** (`43,109` declarations, `154 s`)
    - bundled `nanoda_bin` (`cbf13950...`): **PASS** (`44,949` declarations, `58 s`)
    - `con-leche --verified` (`23a32522...`): **PASS** (`43,112` declarations, `101 s`)
    - `con-ron --verified` (`60f4ca9f...`): **PASS** (`43,112` declarations, `59 s`)
    - standalone `nanoda 0.4.32` (`9b5b5be4...`): **PASS** (`44,949` declarations, `0` errors)
- **Sandboxed `lake comparator` (`bwrap`):** **4/4 PASS**
  - Standard (`lake comparator --config=comparator.json`): **PASS** (`Lean default` accepted).
  - External `nanoda 0.4.32` (`external_kernels.nanoda`): **PASS** (`nanoda` + `Lean default` accepted).
  - Paranoid (`lake comparator --paranoid --config=comparator.json`): **PASS** (all 6 kernels accepted: `Lean paranoid`, `lean4lean` `36,469` decls, `nanoda`, `con-leche --verified` `36,472` decls, `con-ron --verified` `36,472` decls, `Lean default`).
  - Mutated-definition control (`ChartIndex` degree lower bound `1 ≤ γ.degree` changed to `2 ≤ γ.degree` in `RegistryChallenge.lean`): rejected with exit code `1` (`Const does not match between challenge and target 'IsolatedPoints085Registry.chowCoord'`).
