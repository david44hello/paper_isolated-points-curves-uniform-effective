/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/

module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Algebra.Order.BigOperators.Group.Multiset

/-!
# Smoothness of the Fermat hyperplane section (Remark 6.5(2)(a))

Remark 6.5(2) of the paper uses the surface
`X = {z ∈ ℙ⁴ : z₁¹⁶ + z₂¹⁶ + z₃¹⁶ + z₄¹⁶ + z₅¹⁶ = 0, z₁ + z₂ + z₃ + z₄ + 16 z₅ = 0}`.
Part (a) says `X` is smooth: at no nonzero `z ∈ ℂ⁵` on the hyperplane are the gradients
`∇F = (16 z_i¹⁵)_i` of `F = ∑ z_i¹⁶` and `∇G = (1, 1, 1, 1, 16)` of the linear form `G`
linearly dependent. (Jacobian criterion for the complete intersection `F = G = 0`.)

The paper's argument, formalized here: a dependence `a ∇F + b ∇G = 0` with `a ≠ 0` forces
`|z₁| = ⋯ = |z₄| = r > 0` and `|z₅|¹⁵ = 16 r¹⁵`, while the hyperplane gives
`16 |z₅| ≤ |z₁| + ⋯ + |z₄| = 4 r`; together `4¹⁵ · 16 ≤ 1`, which is false. The hypothesis
`F(z) = 0` is not needed: the gradients are independent at every nonzero point of the
hyperplane, which is stronger.
-/

@[expose] public section

namespace IsolatedPoints085

open Finset

/-- The coefficients `(1, 1, 1, 1, 16)` of the hyperplane `z₁ + z₂ + z₃ + z₄ + 16 z₅ = 0`. -/
def fermatCoeff : Fin 5 → ℂ := ![1, 1, 1, 1, 16]

theorem fermat_norm_relation (z : Fin 5 → ℂ) (a b : ℂ)
    (hdep : ∀ i, a * (16 * z i ^ 15) + b * fermatCoeff i = 0) (i : Fin 5) :
    16 * ‖a‖ * ‖z i‖ ^ 15 = ‖b‖ * ‖fermatCoeff i‖ := by
  have h := congrArg norm (eq_neg_of_add_eq_zero_left (hdep i))
  simp only [norm_mul, norm_neg, norm_pow] at h
  have h16 : ‖(16 : ℂ)‖ = 16 := by norm_num
  rw [h16] at h
  rw [← h]
  ring

/-- **Remark 6.5(2)(a)**, Jacobian form. At every nonzero `z ∈ ℂ⁵` with
`z₁ + z₂ + z₃ + z₄ + 16 z₅ = 0`, the gradient `(16 z_i¹⁵)_i` of `∑ z_i¹⁶` and the gradient
`(1, 1, 1, 1, 16)` of the hyperplane are linearly independent: `a ∇F + b ∇G = 0` forces
`a = b = 0`. -/
theorem fermat_hyperplane_jacobian_independent (z : Fin 5 → ℂ) (hz : z ≠ 0)
    (hG : ∑ i, fermatCoeff i * z i = 0) (a b : ℂ)
    (hdep : ∀ i, a * (16 * z i ^ 15) + b * fermatCoeff i = 0) : a = 0 ∧ b = 0 := by
  have hn := fermat_norm_relation z a b hdep
  have c0 : ‖fermatCoeff 0‖ = 1 := by simp [fermatCoeff]
  have c1 : ‖fermatCoeff 1‖ = 1 := by simp [fermatCoeff]
  have c2 : ‖fermatCoeff 2‖ = 1 := by simp [fermatCoeff]
  have c3 : ‖fermatCoeff 3‖ = 1 := by simp [fermatCoeff]
  have c4 : ‖fermatCoeff 4‖ = 16 := by simp [fermatCoeff]
  by_cases ha : a = 0
  · have h0 := hdep 0
    simp [ha, fermatCoeff] at h0
    exact ⟨ha, h0⟩
  exfalso
  have hA : 0 < 16 * ‖a‖ := by positivity
  set A := 16 * ‖a‖ with hAdef
  have n0 := hn 0
  have n1 := hn 1
  have n2 := hn 2
  have n3 := hn 3
  have n4 := hn 4
  rw [c0, mul_one] at n0
  rw [c1, mul_one] at n1
  rw [c2, mul_one] at n2
  rw [c3, mul_one] at n3
  rw [c4] at n4
  -- If `b = 0`, every coordinate vanishes.
  rcases (norm_nonneg b).eq_or_lt with hB | hB
  · apply hz
    have hzero : ∀ i, z i = 0 := by
      intro i
      have h := hn i
      rw [← hB, zero_mul] at h
      have : ‖z i‖ ^ 15 = 0 := by
        rcases mul_eq_zero.mp h with h' | h'
        · exact absurd h' hA.ne'
        · exact h'
      exact norm_eq_zero.mp (pow_eq_zero_iff (by norm_num) |>.mp this)
    exact funext hzero
  -- Otherwise `|z₁| = ⋯ = |z₄|` and `16 |z₅| ≤ 4 |z₁|`, which contradicts `|z₅|¹⁵ = 16 |z₁|¹⁵`.
  have eq_r : ∀ {s : ℝ}, 0 ≤ s → A * s ^ 15 = ‖b‖ → s = ‖z 0‖ := by
    intro s hs h
    have h' : s ^ 15 = ‖z 0‖ ^ 15 := by
      apply mul_left_cancel₀ hA.ne'
      rw [h, n0]
    exact (pow_left_inj₀ hs (norm_nonneg _) (by norm_num)).mp h'
  have r1 := eq_r (norm_nonneg _) n1
  have r2 := eq_r (norm_nonneg _) n2
  have r3 := eq_r (norm_nonneg _) n3
  have hsum : z 0 + z 1 + z 2 + z 3 + 16 * z 4 = 0 := by
    simpa [Fin.sum_univ_five, fermatCoeff] using hG
  have h16 : ‖16 * z 4‖ ≤ ‖z 0‖ + ‖z 1‖ + ‖z 2‖ + ‖z 3‖ := by
    have : 16 * z 4 = -(z 0 + z 1 + z 2 + z 3) := by linear_combination hsum
    rw [this, norm_neg]
    calc ‖z 0 + z 1 + z 2 + z 3‖ ≤ ‖z 0 + z 1 + z 2‖ + ‖z 3‖ := norm_add_le _ _
      _ ≤ ‖z 0 + z 1‖ + ‖z 2‖ + ‖z 3‖ := by gcongr; exact norm_add_le _ _
      _ ≤ ‖z 0‖ + ‖z 1‖ + ‖z 2‖ + ‖z 3‖ := by gcongr; exact norm_add_le _ _
  rw [norm_mul, r1, r2, r3] at h16
  have h16' : ‖(16 : ℂ)‖ = 16 := by norm_num
  rw [h16'] at h16
  have hle : ‖z 4‖ ≤ ‖z 0‖ / 4 := by linarith
  have hpow : A * ‖z 4‖ ^ 15 ≤ A * (‖z 0‖ / 4) ^ 15 := by gcongr
  rw [n4, div_pow, ← mul_div_assoc, n0] at hpow
  have : ‖b‖ / 4 ^ 15 < 16 * ‖b‖ := by
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  linarith

/-- **Remark 6.5(2)(a)**: the Fermat hyperplane section
`X = {∑ z_i¹⁶ = 0, z₁ + z₂ + z₃ + z₄ + 16 z₅ = 0} ⊂ ℙ⁴` is smooth — at every point of its affine
cone other than `0` the Jacobian of `(F, G)` has rank `2`. -/
theorem fermat_hyperplane_section_smooth (z : Fin 5 → ℂ) (hz : z ≠ 0)
    (_hF : ∑ i, z i ^ 16 = 0) (hG : ∑ i, fermatCoeff i * z i = 0) (a b : ℂ)
    (hdep : ∀ i, a * (16 * z i ^ 15) + b * fermatCoeff i = 0) : a = 0 ∧ b = 0 :=
  fermat_hyperplane_jacobian_independent z hz hG a b hdep

/-- **Remark 6.5(2)(c)**: the projection center `p = [1 : 0 : 0 : 0 : -1/16]` lies on the
hyperplane `z₁ + z₂ + z₃ + z₄ + 16 z₅ = 0` but not on `X`, since `1 + 16⁻¹⁶ ≠ 0`. -/
theorem fermat_projection_center :
    (∑ i, fermatCoeff i * (![1, 0, 0, 0, -1 / 16] : Fin 5 → ℂ) i = 0) ∧
      (∑ i, (![1, 0, 0, 0, -1 / 16] : Fin 5 → ℂ) i ^ 16 ≠ 0) := by
  constructor
  · simp [Fin.sum_univ_five, fermatCoeff]
    norm_num
  · simp [Fin.sum_univ_five]
    norm_num

/-- **Remark 6.5(2)(b)**, the algebraic step. For two indices `a, b` of the
hyperplane coefficients `c = (1, 1, 1, 1, 16)` and `μ_a, μ_b ∈ ℂ`, `μ_b ≠ 0`, with
`μ_a¹⁶ + μ_b¹⁶ = 0` (a two-term vanishing subsum of `∑ z_i¹⁶ = 0`), the relation
`c_a μ_a + c_b μ_b = 0` is impossible: it would force `μ_a / μ_b = -c_b / c_a`, a real number,
whose 16th power is `-1`. (Green's theorem, which reduces Brody hyperbolicity to this step, is
cited and not formalized.) -/
theorem fermat_two_block_impossible (a b : Fin 5) (μa μb : ℂ) (hb : μb ≠ 0)
    (hF : μa ^ 16 + μb ^ 16 = 0) : fermatCoeff a * μa + fermatCoeff b * μb ≠ 0 := by
  intro hG
  have hG' : fermatCoeff a * μa = -(fermatCoeff b * μb) := by linear_combination hG
  have h2 : (fermatCoeff a * μa) ^ 16 = (fermatCoeff b * μb) ^ 16 := by
    rw [hG']
    exact Even.neg_pow ⟨8, by norm_num⟩ _
  have h3 : (fermatCoeff a ^ 16 + fermatCoeff b ^ 16) * μb ^ 16 = 0 := by
    linear_combination (fermatCoeff a) ^ 16 * hF - h2
  have hne : fermatCoeff a ^ 16 + fermatCoeff b ^ 16 ≠ 0 := by
    fin_cases a <;> fin_cases b <;> norm_num [fermatCoeff]
  rcases mul_eq_zero.mp h3 with h | h
  · exact hne h
  · exact hb (pow_eq_zero_iff (by norm_num) |>.mp h)

/-- **Remark 6.5(1)**: the branch octic `x⁸ + y⁸ + z⁸ = 0` of the double plane is smooth — its
gradient `(8x⁷, 8y⁷, 8z⁷)` vanishes only at `x = y = z = 0`. -/
theorem octic_branch_curve_smooth (x y z : ℂ) (h : 8 * x ^ 7 = 0 ∧ 8 * y ^ 7 = 0 ∧ 8 * z ^ 7 = 0) :
    x = 0 ∧ y = 0 ∧ z = 0 := by
  obtain ⟨hx, hy, hz⟩ := h
  simp only [mul_eq_zero, OfNat.ofNat_ne_zero, false_or] at hx hy hz
  exact ⟨pow_eq_zero_iff (by norm_num) |>.mp hx, pow_eq_zero_iff (by norm_num) |>.mp hy,
    pow_eq_zero_iff (by norm_num) |>.mp hz⟩

/-- **Remark 6.5(2)(b)**, the counting step. If the at most `5` nonzero coordinates of an
entire curve split into `t ≥ 2` minimal vanishing blocks, each of size `≥ 2`, then `t = 2` and
some block has size exactly `2`. -/
theorem fermat_block_sizes (sizes : Multiset ℕ) (h2 : ∀ s ∈ sizes, 2 ≤ s)
    (ht : 2 ≤ Multiset.card sizes) (hsum : sizes.sum ≤ 5) :
    Multiset.card sizes = 2 ∧ 2 ∈ sizes := by
  have hle := Multiset.card_nsmul_le_sum (s := sizes) (a := 2) h2
  rw [smul_eq_mul] at hle
  have hcard : Multiset.card sizes = 2 := by omega
  refine ⟨hcard, ?_⟩
  obtain ⟨a, b, rfl⟩ := Multiset.card_eq_two.mp hcard
  have ha := h2 a (by simp)
  have hb := h2 b (by simp)
  simp only [Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton] at hsum
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton]
  omega

end IsolatedPoints085

end
