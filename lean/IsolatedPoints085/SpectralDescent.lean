/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/

module

public import IsolatedPoints085.SpectralFloor

/-!
# The descent inequality of the Poincaré–Rosati lemma (Lemma 4.4(2))

In the proof of Lemma 4.4 (`lem:poincare-rosati`), the operator
`Ψ = d₁ ∑_{i=1}^s π_i` is a positive combination of orthogonal projections `π_i`; its eigenvalues
are roots of the integral characteristic polynomial of `Ψ₀` on `H₁(B^⊥, ℤ)`, all in
`(0, s d₁]`; and `‖π_i(P_inv)‖ ≤ U` for every `i`. The paper concludes
`ĥ(P_inv) ≤ (s d₁)^{2g} U²`.

`spectral_descent`: in a finite-dimensional real inner product space, with `c = s d₁` and
`n = deg q`, `‖x‖² ≤ c^n U²`. Proof: the spectral floor gives
`‖x‖² / c^{n-1} ≤ ⟪x, Ψ x⟫ = d₁ ∑ ‖π_i x‖² ≤ s d₁ U² = c U²`.
-/

@[expose] public section

namespace IsolatedPoints085

open Polynomial

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- **Lemma 4.4(2), descent inequality.** Let `π₁, …, π_s` be orthogonal projections
(self-adjoint idempotents) of a finite-dimensional real inner product space `V`, `d₁ ≥ 0`, and
`Ψ = d₁ ∑ π_i`. Let `q ∈ ℤ[X]` be monic with `deg q` real roots, all in `(0, s d₁]`, and let
every eigenvalue of `Ψ` be a root of `q`. If `‖π_i x‖ ≤ U` for all `i`, then
`‖x‖² ≤ (s d₁)^{deg q} U²`. -/
theorem spectral_descent {s : ℕ} {d₁ : ℝ} (hd₁ : 0 ≤ d₁) (π : Fin s → V →ₗ[ℝ] V)
    (hπs : ∀ i, (π i).IsSymmetric) (hπi : ∀ i, (π i).comp (π i) = π i)
    (q : ℤ[X]) (hq : q.Monic)
    (hsplit : Multiset.card (q.map (Int.castRingHom ℝ)).roots = q.natDegree)
    (hroots : ∀ y ∈ (q.map (Int.castRingHom ℝ)).roots, 0 < y ∧ y ≤ (s : ℝ) * d₁)
    (hev : ∀ μ : ℝ, Module.End.HasEigenvalue (d₁ • ∑ i, π i) μ →
      (q.map (Int.castRingHom ℝ)).IsRoot μ)
    {U : ℝ} (x : V) (hx : ∀ i, ‖π i x‖ ≤ U) :
    ‖x‖ ^ 2 ≤ ((s : ℝ) * d₁) ^ q.natDegree * U ^ 2 := by
  have hΨ : (d₁ • ∑ i, π i).IsSymmetric := by
    intro u v
    simp only [LinearMap.smul_apply, LinearMap.sum_apply, real_inner_smul_left,
      real_inner_smul_right, sum_inner, inner_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ => hπs i u v
  rcases Nat.eq_zero_or_pos q.natDegree with hn | hn
  · -- `deg q = 0`: `q = 1` has no roots, so `Ψ` has no eigenvalue and `V = 0`.
    have hq1 : q.map (Int.castRingHom ℝ) = 1 := by
      refine Polynomial.eq_one_of_monic_natDegree_zero (hq.map _) ?_
      rw [natDegree_map_eq_of_injective Int.cast_injective, hn]
    have hfr : Module.finrank ℝ V = 0 := by
      by_contra hne
      have hroot := hev _ (hΨ.hasEigenvalue_eigenvalues rfl ⟨0, Nat.pos_of_ne_zero hne⟩)
      rw [hq1] at hroot
      simp at hroot
    have hsub : Subsingleton V := Module.finrank_zero_iff.mp hfr
    rw [Subsingleton.elim x 0, norm_zero, hn, pow_zero, one_mul, zero_pow two_ne_zero]
    exact sq_nonneg U
  · obtain ⟨r, hr⟩ := Multiset.card_pos_iff_exists_mem.1 (by rw [hsplit]; exact hn)
    have hc : 0 < (s : ℝ) * d₁ := lt_of_lt_of_le (hroots r hr).1 (hroots r hr).2
    have hfloor := spectral_floor_selfAdjoint_of_isRoot _ hΨ q hq hsplit hroots hev x
    have hinner : inner ℝ x ((d₁ • ∑ i, π i) x) = d₁ * ∑ i, ‖π i x‖ ^ 2 := by
      rw [LinearMap.smul_apply, LinearMap.sum_apply, real_inner_smul_right, inner_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      have hidem : π i (π i x) = π i x := LinearMap.congr_fun (hπi i) x
      conv_lhs => rw [← hidem]
      rw [← hπs i x (π i x), real_inner_self_eq_norm_sq]
    have hbound : d₁ * ∑ i, ‖π i x‖ ^ 2 ≤ ((s : ℝ) * d₁) * U ^ 2 := by
      have hsum : ∑ i, ‖π i x‖ ^ 2 ≤ ∑ _i : Fin s, U ^ 2 :=
        Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hx i) 2
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
      have := mul_le_mul_of_nonneg_left hsum hd₁
      linarith
    have hcn : 0 < ((s : ℝ) * d₁) ^ (q.natDegree - 1) := pow_pos hc _
    have key : ‖x‖ ^ 2 / ((s : ℝ) * d₁) ^ (q.natDegree - 1) ≤ ((s : ℝ) * d₁) * U ^ 2 := by
      calc ‖x‖ ^ 2 / ((s : ℝ) * d₁) ^ (q.natDegree - 1)
          = 1 / ((s : ℝ) * d₁) ^ (q.natDegree - 1) * ‖x‖ ^ 2 := by ring
        _ ≤ inner ℝ x ((d₁ • ∑ i, π i) x) := hfloor
        _ = d₁ * ∑ i, ‖π i x‖ ^ 2 := hinner
        _ ≤ ((s : ℝ) * d₁) * U ^ 2 := hbound
    rw [div_le_iff₀ hcn] at key
    have hpow : ((s : ℝ) * d₁) ^ q.natDegree =
        ((s : ℝ) * d₁) ^ (q.natDegree - 1) * ((s : ℝ) * d₁) := by
      rw [← pow_succ, Nat.sub_add_cancel hn]
    rw [hpow]
    linarith

end IsolatedPoints085

end
