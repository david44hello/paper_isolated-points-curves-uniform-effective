/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/

module

public import Mathlib.Algebra.CharZero.Defs
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Data.Finsupp.Weight
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import IsolatedPoints085

/-!
# Comparator solution

Proves the statement of `RegistryChallenge.lean` directly in term mode by
`IsolatedPoints085.chart_cutout_weight_all` from the library `IsolatedPoints085/`.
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

theorem lem_2_2_chart_cutout_weight {K : Type*} [Field K] [IsAlgClosed K] [CharZero K]
    {N d σ : ℕ} (m : ℕ)
    (hBrill : CutOutInWeightOn (d + 1) (Set.range (chowCoord (K := K) (N := N) (d := d))))
    (G : Set (MvPolynomial (Fin (N + 1)) K)) (hG : ∀ F ∈ G, ∃ e ≤ σ, F.IsHomogeneous e) :
    CutOutInWeightOn (max (d + 1) (d * σ))
      {c | ∃ x : Fin d → Fin (N + 1) → K,
        (∀ r, ∑ j : Fin (N + 1), (m : K) ^ (j : ℕ) * x r j ≠ 0) ∧
        (∀ r, ∀ F ∈ G, MvPolynomial.eval (x r) F = 0) ∧
        chowCoord (fun r i => x r i.succ / ∑ j : Fin (N + 1), (m : K) ^ (j : ℕ) * x r j) = c} :=
  IsolatedPoints085.chart_cutout_weight_all m hBrill G hG

end IsolatedPoints085Registry

end
