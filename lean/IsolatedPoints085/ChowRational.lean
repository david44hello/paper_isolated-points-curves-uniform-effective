/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/

module

public import IsolatedPoints085.ChowChart
public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.Algebra.Algebra.Equiv

/-!
# Rational cycles have rational chart coordinates (Lemma 2.2, Part 1)

Lemma 2.2(1) says the Chow-form embedding sends `K`-rational effective `0`-cycles to `K`-rational
points. On the chart `V_0`: the coordinates `chowCoord y` do not depend on the order of the
points (`chowCoord_perm`) and commute with ring homomorphisms (`chowCoord_map`); hence if an
automorphism `σ` of `L` over `K` permutes the points of the cycle, it fixes every coordinate
(`chowCoord_fixed`). The full Galois fixed-field equivalence (`L/K` Galois of characteristic `0`,
finite or infinite) is proved in `IsolatedPoints085.ChowGalois` (`chowCoord_rational_iff`).
-/

@[expose] public section

namespace IsolatedPoints085

open MvPolynomial

theorem chowCoord_perm {K : Type*} [Field K] {N d : ℕ} (y : Fin d → Fin N → K)
    (π : Equiv.Perm (Fin d)) : chowCoord (fun r => y (π r)) = chowCoord y := by
  funext γ
  simp only [chowCoord]
  rw [Equiv.prod_comp π (fun r => (1 + ∑ j, C (y r j) * X j : MvPolynomial (Fin N) K))]

theorem chowCoord_map {K L : Type*} [Field K] [Field L] {N d : ℕ} (φ : K →+* L)
    (y : Fin d → Fin N → K) (γ : ChartIndex N d) :
    chowCoord (fun r j => φ (y r j)) γ = φ (chowCoord y γ) := by
  simp only [chowCoord]
  rw [← MvPolynomial.coeff_map]
  congr 1
  simp [map_prod, map_add, map_sum, map_mul, MvPolynomial.map_C, MvPolynomial.map_X]

/-- **Lemma 2.2(1)**, rationality on the chart `V_0`: if an automorphism `σ` of `L` over `K`
permutes the points `y^(1), …, y^(d)` of a cycle (`σ(y^(r)) = y^(π r)`), then `σ` fixes every
chart coordinate `c̃_γ(y)`. -/
theorem chowCoord_fixed {K L : Type*} [Field K] [Field L] [Algebra K L] {N d : ℕ}
    (y : Fin d → Fin N → L) (σ : L ≃ₐ[K] L) (π : Equiv.Perm (Fin d))
    (h : ∀ r j, σ (y r j) = y (π r) j) (γ : ChartIndex N d) :
    σ (chowCoord y γ) = chowCoord y γ := by
  have h1 := chowCoord_map (σ : L →+* L) y γ
  simp only [RingHom.coe_coe] at h1
  rw [← h1]
  have hfun : (fun r j => σ (y r j)) = fun r => y (π r) := by
    funext r j
    exact h r j
  rw [hfun, chowCoord_perm]

end IsolatedPoints085

end
