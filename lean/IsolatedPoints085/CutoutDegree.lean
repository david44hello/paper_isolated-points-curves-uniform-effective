/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/

module

public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities

/-!
# Power sums are polynomials of degree `≤ s` in the elementary symmetric functions
# (Lemma 2.2, Step 2(b): the degree bound `deg Q_β ≤ |β|`)

In the proof of Lemma 2.2 (`lem:chow-cutout`), the power sums
`p_β(y) = ∑_r (y^{(r)})^β` are written as universal polynomials `Q_β(c̃)` with rational
coefficients in the Chow coordinates `c̃_γ`, and the cutout weight `max(d + 1, dσ)` rests on the
bound `deg Q_β ≤ |β|`. This file proves the univariate case (`N = 1`, where `c̃_k = e_k(y)` is
the `k`-th elementary symmetric function of `y₁, …, y_d`):

* `psum_eq_aeval_esymm` — universal identity in `ℚ[X_1, …, X_d]`: for `s ≥ 1` there is
  `Q_s ∈ ℚ[E_1, …, E_d]` of total degree `≤ s` with `p_s = Q_s(e_1, …, e_d)`.
* `sum_pow_eq_aeval_esymm` — the same `Q_s` works in every field `K` of characteristic `0`:
  `∑_r y_r^s = Q_s(e_1(y), …, e_d(y))` for all `y ∈ K^d`.
-/

@[expose] public section

open MvPolynomial Finset

namespace IsolatedPoints085

/-- Each `e_i` (`i ≥ 1`) is a polynomial of total degree `≤ 1` in the variables
`E_k ↦ e_{k+1}` (`k < d`): it is `E_{i-1}` if `i ≤ d`, and `0` if `i > d`. -/
theorem esymm_eq_aeval_of_le_one (d i : ℕ) (hi : 1 ≤ i) :
    ∃ E : MvPolynomial (Fin d) ℚ, E.totalDegree ≤ 1 ∧
      aeval (fun k : Fin d => esymm (Fin d) ℚ (k.val + 1)) E = esymm (Fin d) ℚ i := by
  by_cases hid : i ≤ d
  · refine ⟨X ⟨i - 1, by omega⟩, (totalDegree_X _).le, ?_⟩
    rw [aeval_X]
    congr 1
    show i - 1 + 1 = i
    omega
  · refine ⟨0, by simp, ?_⟩
    rw [map_zero, esymm, Finset.powersetCard_eq_empty.2 (by simp; omega), Finset.sum_empty]

/-- **Lemma 2.2 Step 2(b), univariate degree bound (universal form).** For every `s ≥ 1` the
power sum `p_s = ∑_r X_r^s ∈ ℚ[X_1, …, X_d]` equals `Q_s(e_1, …, e_d)` for some
`Q_s ∈ ℚ[E_1, …, E_d]` of total degree at most `s`. -/
theorem psum_eq_aeval_esymm (d : ℕ) (s : ℕ) (hs : 1 ≤ s) :
    ∃ Q : MvPolynomial (Fin d) ℚ, Q.totalDegree ≤ s ∧
      aeval (fun k : Fin d => esymm (Fin d) ℚ (k.val + 1)) Q = psum (Fin d) ℚ s := by
  induction s using Nat.strong_induction_on with
  | _ s ih =>
  choose! E hEdeg hEval using esymm_eq_aeval_of_le_one d
  choose! Q hQdeg hQval using ih
  refine ⟨C ((-1) ^ (s + 1) * (s : ℚ)) * E s -
      ∑ a ∈ antidiagonal s with a.1 ∈ Set.Ioo 0 s, C ((-1) ^ a.1) * (E a.1 * Q a.2), ?_, ?_⟩
  · refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
    · refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_C, zero_add]
      exact (hEdeg s hs).trans hs
    · refine totalDegree_finsetSum_le fun a ha => ?_
      rw [Finset.mem_filter, Finset.mem_antidiagonal, Set.mem_Ioo] at ha
      obtain ⟨hsum, h0, hlt⟩ := ha
      refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_C, zero_add]
      refine (totalDegree_mul _ _).trans ?_
      have h1 := hEdeg a.1 h0
      have h2 := hQdeg a.2 (by omega) (by omega)
      omega
  · rw [psum_eq_mul_esymm_sub_sum (Fin d) ℚ s hs, map_sub, map_mul, map_sum, hEval s hs]
    congr 1
    · simp
    · refine Finset.sum_congr rfl fun a ha => ?_
      rw [Finset.mem_filter, Finset.mem_antidiagonal, Set.mem_Ioo] at ha
      obtain ⟨hsum, h0, hlt⟩ := ha
      rw [map_mul, map_mul, hEval a.1 h0, hQval a.2 (by omega) (by omega), aeval_C]
      simp [MvPolynomial.algebraMap_eq, mul_assoc]

/-- **Lemma 2.2 Step 2(b), univariate degree bound.** For every `s ≥ 1` there is a universal
`Q_s ∈ ℚ[E_1, …, E_d]` of total degree at most `s` such that, in every field `K` of
characteristic `0`, `∑_r y_r^s = Q_s(e_1(y), …, e_d(y))` for all `y ∈ K^d`. -/
theorem sum_pow_eq_aeval_esymm (d : ℕ) {s : ℕ} (hs : 1 ≤ s) :
    ∃ Q : MvPolynomial (Fin d) ℚ, Q.totalDegree ≤ s ∧
      ∀ (K : Type*) [Field K] [CharZero K] (y : Fin d → K),
        ∑ r, y r ^ s = aeval (fun k : Fin d => (Finset.univ.val.map y).esymm (k.val + 1)) Q := by
  obtain ⟨Q, hdeg, hQ⟩ := psum_eq_aeval_esymm d s hs
  refine ⟨Q, hdeg, fun K _ _ y => ?_⟩
  have h := AlgHom.congr_fun (comp_aeval (R := ℚ) (f := fun k : Fin d =>
    esymm (Fin d) ℚ (k.val + 1)) (aeval y)) Q
  rw [AlgHom.comp_apply, hQ] at h
  simp only [aeval_esymm_eq_multiset_esymm] at h
  rw [← h]
  simp [psum]

end IsolatedPoints085

end
