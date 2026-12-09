/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/

module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-!
# The univariate Chow specialization (Lemma 4.6, algebraic part)

For the points `x^(1), …, x^(e) ∈ K^{m+1}` of a cycle with `x^(j)_a ≠ 0` for all `j`, and an index
`b ≠ a`, setting `U_a = T`, `U_b = -1` and `U_c = 0` (`c ∉ {a, b}`) in the Chow form
`∏_j ∑_i x^(j)_i U_i` gives `q_{a,b}(T) = ∏_j (x^(j)_a T - x^(j)_b)`, a nonzero polynomial vanishing at
every `x^(j)_b / x^(j)_a`. (The height estimate of Lemma 4.6, via Cauchy's root bound, is not formalized.)
-/

@[expose] public section

namespace IsolatedPoints085

open Polynomial

/-- The substitution `U_a = T`, `U_b = -1`, `U_c = 0` otherwise. -/
noncomputable def chowSpecVal {K : Type*} [Field K] {m : ℕ} (a b : Fin (m + 1)) (i : Fin (m + 1)) :
    K[X] :=
  if i = a then X else if i = b then -1 else 0

/-- **Lemma 4.6**, the specialization: the Chow form at `U_a = T`, `U_b = -1`, `U_c = 0` is
`∏_j (x^(j)_a T - x^(j)_b)`. -/
theorem chow_specialization {K : Type*} [Field K] {m e : ℕ} (x : Fin e → Fin (m + 1) → K)
    {a b : Fin (m + 1)} (hab : a ≠ b) :
    MvPolynomial.aeval (chowSpecVal a b)
        (∏ j, ∑ i, MvPolynomial.C (x j i) * MvPolynomial.X i : MvPolynomial (Fin (m + 1)) K) =
      ∏ j, (C (x j a) * X - C (x j b)) := by
  rw [map_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [map_sum]
  simp only [map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X, chowSpecVal, algebraMap_eq]
  rw [Fintype.sum_eq_add a b hab]
  · simp [Ne.symm hab]
    ring
  · rintro i ⟨hia, hib⟩
    simp [hia, hib]

/-- **Lemma 4.6**: `q_{a,b}` is nonzero when every `x^(j)_a ≠ 0`, and vanishes at every
`x^(j)_b / x^(j)_a`. -/
theorem chow_specialization_root {K : Type*} [Field K] {m e : ℕ} (x : Fin e → Fin (m + 1) → K)
    (a b : Fin (m + 1)) (ha : ∀ j, x j a ≠ 0) :
    (∏ j, (C (x j a) * X - C (x j b)) : K[X]) ≠ 0 ∧
      ∀ j, (∏ j', (C (x j' a) * X - C (x j' b)) : K[X]).eval (x j b / x j a) = 0 := by
  constructor
  · rw [Finset.prod_ne_zero_iff]
    intro j _ h
    have := congrArg (Polynomial.coeff · 1) h
    simp [coeff_C, ha j] at this
  · intro j
    rw [eval_prod]
    apply Finset.prod_eq_zero (Finset.mem_univ j)
    simp only [eval_sub, eval_mul, eval_C, eval_X]
    field_simp [ha j]
    ring

end IsolatedPoints085

end
