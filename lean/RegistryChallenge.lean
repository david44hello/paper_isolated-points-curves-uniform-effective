/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/

module

public import Mathlib.Algebra.CharZero.Defs
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Data.Finsupp.Weight
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Comparator challenge — Uniform Chow-Chart Cutout Degree Bound (`Lemma 2.2, Part 2(b)`)

Standalone statement-side challenge for **Lemma 2.2, Part 2(b)** of
*"Rank-Free Uniform Boundedness and Explicit Effective Heights in Every Degree:
Isolated Points on Curves, Symmetric-Power Mordell–Lang, and Bombieri–Lang"*
(Dave Goel, `v1.10`):

* `lem_2_2_chart_cutout_weight` (**Lemma 2.2, Part 2(b)** on every Vandermonde affine chart `U_m`,
  conditional on Brill's equations `hBrill`): over an algebraically closed field `K` of
  characteristic `0`, let `G` be a family of homogeneous polynomials in `K[X_0, …, X_N]` of
  degrees `≤ σ` cutting out `X ⊆ ℙ^N`, and let `m : ℕ`. Transporting the Vandermonde chart
  `U_m = {ℓ_m(x) = ∑_{j=0}^N m^j x_j ≠ 0}` onto `V_0` via the projective linear change of
  coordinates `g_m : [x_0 : x_1 : … : x_N] ↦ [ℓ_m(x) : x_1 : … : x_N]` sends a `d`-tuple of points
  `x^(1), …, x^(d)` on `X ∩ U_m` to the affine Chow-coordinate tuple `chowCoord y'` with
  `y'^(r)_i = x^(r)_{i+1} / ℓ_m(x^(r))`. Taking the classical Brill–Gordan degree-`(d + 1)`
  cutout of `Split_d(ℙ^N) ∩ V_0` (`Set.range chowCoord`) as the explicit named `Prop` hypothesis
  `hBrill`, the resulting affine Chow-coordinate image of `Sym^d X` in `U_m` is cut out
  set-theoretically by polynomials of total degree `≤ max(d + 1, dσ)`.

Statement side only: the single compared theorem below is deliberately left open. Its proof lives
in `IsolatedPoints085/` and `RegistrySolution.lean`, which compile with zero open proofs and zero
custom Lean axioms on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

Additional supporting algebraic, spectral, and combinatorial engines from the paper (Vandermonde
chart cover, Chow injectivity and Galois rationality, coordinate count `M(N,d) = C(N+d,d) - 1`,
power-sum degree and Newton cutout bounds, Tate telescoping, Poincaré–Rosati spectral descent,
univariate Chow specialization, Reid–Tai stabilizer spectrum/age/determinant, and Remark 6.5
Jacobian/combinatorial checks) are proved in the companion library `IsolatedPoints085/`. The
paper's arithmetic-geometric theorems on curves, Jacobians, symmetric-power Mordell–Lang, heights,
and higher-dimensional Bombieri–Lang (Theorems 1.1–1.4, 3.1 Steps 2–5, 4.7, 5.4–5.6, 6.3–6.4;
Corollaries 3.2–3.3, 4.8) rest on external literature results (Inputs A–D) and scheme/Jacobian/
height infrastructure not yet in Mathlib; they are NOT formalized here.
-/

@[expose] public section

namespace IsolatedPoints085Registry

open Finset

/-- Multi-indices `γ` with `1 ≤ |γ| ≤ d`: the coordinates of the affine chart `V_0`. -/
def ChartIndex (N d : ℕ) : Type := {γ : Fin N →₀ ℕ // 1 ≤ γ.degree ∧ γ.degree ≤ d}

/-- The affine Chow coordinates `c̃_γ(y)`: the coefficient of `u^γ` in
`∏_r (1 + ∑_j y^(r)_j u_j)`. -/
noncomputable def chowCoord {K : Type*} [Field K] {N d : ℕ} (y : Fin d → Fin N → K)
    (γ : ChartIndex N d) : K :=
  (∏ r, (1 + ∑ j, MvPolynomial.C (y r j) * MvPolynomial.X j) : MvPolynomial (Fin N) K).coeff γ.1

/-- Cutout weight `≤ δ` on an arbitrary index type `ι`: `S ⊆ K^ι` is the common zero set of a
family of polynomials of total degree `≤ δ`. -/
def CutOutInWeightOn {ι K : Type*} [Field K] (δ : ℕ) (S : Set (ι → K)) : Prop :=
  ∃ T : Set (MvPolynomial ι K), (∀ A ∈ T, A.totalDegree ≤ δ) ∧
    S = {x | ∀ A ∈ T, MvPolynomial.eval x A = 0}

/-- **Lemma 2.2, Part 2(b)** (uniform cutout weight of `Sym^d X` on every Vandermonde chart
`U_m`), conditional on Brill's equations (`hBrill`). Let `K` be an algebraically closed field of
characteristic `0`, let `G` be a family of homogeneous polynomials in `K[X_0, …, X_N]` of degrees
`≤ σ` cutting out `X ⊆ ℙ^N`, and let `m : ℕ`. On the Vandermonde affine chart
`U_m = {ℓ_m(x) = ∑_{j=0}^N m^j x_j ≠ 0}`, identified with `V_0` via the projective linear change
of coordinates `g_m : [x_0 : x_1 : … : x_N] ↦ [ℓ_m(x) : x_1 : … : x_N]`, a `d`-tuple of points
`x^(1), …, x^(d)` on `X` with `ℓ_m(x^(r)) ≠ 0` has affine Chow coordinates `chowCoord y'` where
`y'^(r)_i = x^(r)_{i+1} / ℓ_m(x^(r))`. Assuming `Set.range chowCoord` (the `K`-points of
`Split_d(ℙ^N) ∩ V_0`) is cut out set-theoretically in total degree `≤ d + 1` (Brill's equations,
`hBrill`), the resulting affine Chow-coordinate image of `Sym^d X` in `U_m` is cut out
set-theoretically in total degree `≤ max(d + 1, dσ)`. -/
theorem lem_2_2_chart_cutout_weight {K : Type*} [Field K] [IsAlgClosed K] [CharZero K]
    {N d σ : ℕ} (m : ℕ)
    (hBrill : CutOutInWeightOn (d + 1) (Set.range (chowCoord (K := K) (N := N) (d := d))))
    (G : Set (MvPolynomial (Fin (N + 1)) K)) (hG : ∀ F ∈ G, ∃ e ≤ σ, F.IsHomogeneous e) :
    CutOutInWeightOn (max (d + 1) (d * σ))
      {c | ∃ x : Fin d → Fin (N + 1) → K,
        (∀ r, ∑ j : Fin (N + 1), (m : K) ^ (j : ℕ) * x r j ≠ 0) ∧
        (∀ r, ∀ F ∈ G, MvPolynomial.eval (x r) F = 0) ∧
        chowCoord (fun r i => x r i.succ / ∑ j : Fin (N + 1), (m : K) ^ (j : ℕ) * x r j) = c} :=
  sorry

end IsolatedPoints085Registry

end
