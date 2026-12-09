/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/

module

public import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities
public import Mathlib.RingTheory.Polynomial.Vieta

/-!
# The power-sum cutout in characteristic `0` (Lemma 2.2, Step 2(b))

Step 2(b) of Lemma 2.2 cuts out `ι(Sym^d X) ∩ V_0` inside the Chow variety by the
polynomials `R_{F,j}(c̃) = ∑_{r=1}^{d} f(y^(r))^j` for `1 ≤ j ≤ d`, and uses Newton's
identities in characteristic `0`: `R_{F,1} = ⋯ = R_{F,d} = 0` holds if and only if
`f(y^(r)) = 0` for every `r`.

`power_sums_eq_zero_iff` is that statement for any `d` elements of a field of
characteristic `0`; `power_sum_cutout` is its form for a function `f` evaluated at the `d`
points of a zero-cycle. The proof: Newton's identity
`k · e_k = (-1)^(k+1) ∑_{i<k} (-1)^i e_i p_{k-i}` (Mathlib's `MvPolynomial.mul_esymm_eq_sum`)
with `p_1 = ⋯ = p_d = 0` gives `k · e_k = 0`, hence `e_k = 0` for `1 ≤ k ≤ d`; then
`∏_r (T - a_r) = T^d` by Vieta, so every `a_r` is a root of `T^d`.
-/

@[expose] public section

namespace IsolatedPoints085

open Finset MvPolynomial

/-- If the first `d` power sums of `a : Fin d → K` vanish, all elementary symmetric
functions `e_1, …, e_d` of `a` vanish (characteristic `0`). -/
theorem esymm_eq_zero_of_psum_eq_zero {K : Type*} [Field K] [CharZero K] {d : ℕ}
    (a : Fin d → K) (hp : ∀ j ∈ Icc 1 d, ∑ r, a r ^ j = 0) (k : ℕ) (hk : k ∈ Icc 1 d) :
    aeval a (esymm (Fin d) K k) = 0 := by
  have hN := congrArg (aeval a) (MvPolynomial.mul_esymm_eq_sum (Fin d) K k)
  have hsum : aeval a (∑ x ∈ antidiagonal k with x.1 < k,
      (-1 : MvPolynomial (Fin d) K) ^ x.1 * esymm (Fin d) K x.1 * psum (Fin d) K x.2) = 0 := by
    rw [map_sum]
    apply sum_eq_zero
    intro x hx
    rw [mem_filter, mem_antidiagonal] at hx
    have hx2 : x.2 ∈ Icc 1 d := by
      rw [mem_Icc] at hk ⊢
      omega
    rw [map_mul, show aeval a (psum (Fin d) K x.2) = ∑ r, a r ^ x.2 by simp [psum],
      hp x.2 hx2, mul_zero]
  rw [map_mul, map_mul, hsum, mul_zero, map_natCast] at hN
  have hk0 : (k : K) ≠ 0 := by
    rw [mem_Icc] at hk
    exact_mod_cast (show k ≠ 0 by omega)
  exact (mul_eq_zero.mp hN).resolve_left hk0

/-- **Lemma 2.2, Step 2(b)** (Newton's identities in characteristic `0`). For `d` elements
`a_1, …, a_d` of a field of characteristic `0`, the power sums `∑_r a_r^j` vanish for all
`1 ≤ j ≤ d` if and only if every `a_r` is `0`. -/
theorem power_sums_eq_zero_iff {K : Type*} [Field K] [CharZero K] {d : ℕ} (a : Fin d → K) :
    (∀ j ∈ Icc 1 d, ∑ r, a r ^ j = 0) ↔ ∀ r, a r = 0 := by
  constructor
  · intro hp s
    -- Vieta: `∏_r (T - a_r) = ∑_j (-1)^j e_j T^(d-j)`, which is `T^d` here.
    have hV := Multiset.prod_X_sub_X_eq_sum_esymm (univ.val.map a)
    have hE : ∀ j ∈ Icc 1 d, (univ.val.map a).esymm j = 0 := by
      intro j hj
      rw [← MvPolynomial.aeval_esymm_eq_multiset_esymm (Fin d) K]
      exact esymm_eq_zero_of_psum_eq_zero a hp j hj
    have hd : d ≠ 0 := by
      have := s.isLt
      omega
    have hev := congrArg (Polynomial.eval (a s)) hV
    rw [Polynomial.eval_multiset_prod] at hev
    have hzero : (Multiset.map (Polynomial.eval (a s))
        (Multiset.map (fun t => Polynomial.X - Polynomial.C t) (univ.val.map a))).prod = 0 := by
      apply Multiset.prod_eq_zero
      rw [Multiset.mem_map]
      refine ⟨Polynomial.X - Polynomial.C (a s), Multiset.mem_map.mpr
        ⟨a s, Multiset.mem_map_of_mem a (mem_univ_val s), rfl⟩, by simp⟩
    rw [hzero, Polynomial.eval_finsetSum] at hev
    simp only [Multiset.card_map, card_val, card_univ, Fintype.card_fin] at hev
    rw [sum_range_succ', sum_eq_zero] at hev
    · have h0 : (univ.val.map a).esymm 0 = 1 := by simp [Multiset.esymm]
      rw [h0] at hev
      simp only [pow_zero, one_mul, map_one, tsub_zero, zero_add, Polynomial.eval_pow,
        Polynomial.eval_X] at hev
      exact pow_eq_zero_iff hd |>.mp hev.symm
    · intro j hj
      rw [mem_range] at hj
      rw [hE (j + 1) (by rw [mem_Icc]; omega)]
      simp
  · intro h j hj
    rw [mem_Icc] at hj
    simp [h, zero_pow (show j ≠ 0 by omega)]

/-- **Lemma 2.2, Step 2(b)**, in the form used for the cutout of `Sym^d X`: for a function
`f` on points and a `d`-tuple of points `y^(1), …, y^(d)` (characteristic `0`),
`∑_r f(y^(r))^j = 0` for all `1 ≤ j ≤ d` if and only if `f(y^(r)) = 0` for every `r`. -/
theorem power_sum_cutout {K P : Type*} [Field K] [CharZero K] {d : ℕ} (f : P → K)
    (y : Fin d → P) :
    (∀ j ∈ Icc 1 d, ∑ r, f (y r) ^ j = 0) ↔ ∀ r, f (y r) = 0 :=
  power_sums_eq_zero_iff (fun r => f (y r))

end IsolatedPoints085

end
