/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/

module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.CharZero.Defs

/-!
# The Vandermonde affine cover of the Chow variety (Lemma 2.2, Part 2(a))

For `m = 0, 1, …, dN` the paper uses the linear form `ℓ_m(x) = ∑_{j=0}^{N} m^j x_j`.
Part 2(a) of Lemma 2.2 says that the `dN + 1` charts `U_m = {H(1, m, …, m^N) ≠ 0}` cover
the Chow variety of completely reducible degree-`d` forms: for every `d` nonzero vectors
`x^(1), …, x^(d)` in `k^(N+1)` there is an `m ∈ {0, …, dN}` with
`H(1, m, …, m^N) = ∏_r ℓ_m(x^(r)) ≠ 0`.

The proof here is the paper's: each `ℓ_m(x^(r))` is the value at `m` of the nonzero
polynomial `∑_j x^(r)_j T^j` of degree `≤ N`, so the product is a nonzero polynomial of
degree `≤ dN`, which cannot vanish at the `dN + 1` distinct points `0, 1, …, dN` of a field
of characteristic `0`.
-/

@[expose] public section

namespace IsolatedPoints085

open Polynomial Finset

/-- The polynomial `∑_{j=0}^{N} v_j T^j` whose value at `m` is `ℓ_m(v)`. -/
noncomputable def vandermondePoly {K : Type*} [Field K] {N : ℕ} (v : Fin (N + 1) → K) : K[X] :=
  ∑ j : Fin (N + 1), C (v j) * X ^ (j : ℕ)

theorem vandermondePoly_eval {K : Type*} [Field K] {N : ℕ} (v : Fin (N + 1) → K) (t : K) :
    (vandermondePoly v).eval t = ∑ j : Fin (N + 1), v j * t ^ (j : ℕ) := by
  simp [vandermondePoly, eval_finsetSum]

theorem vandermondePoly_coeff {K : Type*} [Field K] {N : ℕ} (v : Fin (N + 1) → K)
    (i : Fin (N + 1)) : (vandermondePoly v).coeff i = v i := by
  rw [vandermondePoly, finsetSum_coeff, Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    rw [coeff_C_mul_X_pow, ite_eq_right_iff]
    exact fun h => absurd (Fin.ext h.symm) hji
  · simp

theorem vandermondePoly_ne_zero {K : Type*} [Field K] {N : ℕ} {v : Fin (N + 1) → K}
    (hv : v ≠ 0) : vandermondePoly v ≠ 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
  intro h
  apply hi
  rw [← vandermondePoly_coeff v i, h, coeff_zero, Pi.zero_apply]

theorem vandermondePoly_natDegree_le {K : Type*} [Field K] {N : ℕ} (v : Fin (N + 1) → K) :
    (vandermondePoly v).natDegree ≤ N := by
  apply natDegree_sum_le_of_forall_le
  intro j _
  exact (natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.mp j.isLt)

/-- **Lemma 2.2, Part 2(a)** (Vandermonde affine cover). Over a field of characteristic `0`,
for any `d` nonzero vectors `x^(1), …, x^(d)` in `K^(N+1)` there is an integer
`m ∈ {0, …, dN}` with `∏_r ∑_{j=0}^{N} x^(r)_j m^j ≠ 0`; that is, the `dN + 1` charts
`U_0, …, U_{dN}` cover every completely reducible form `∏_r (∑_j x^(r)_j U_j)`. -/
theorem vandermonde_chart_cover {K : Type*} [Field K] [CharZero K] {N d : ℕ}
    (x : Fin d → Fin (N + 1) → K) (hx : ∀ r, x r ≠ 0) :
    ∃ m ∈ range (d * N + 1), ∏ r, ∑ j : Fin (N + 1), x r j * (m : K) ^ (j : ℕ) ≠ 0 := by
  classical
  set Q : K[X] := ∏ r, vandermondePoly (x r) with hQ
  have hQ0 : Q ≠ 0 := prod_ne_zero_iff.mpr fun r _ => vandermondePoly_ne_zero (hx r)
  have hQdeg : Q.natDegree ≤ d * N := by
    refine (natDegree_prod_le _ _).trans ?_
    calc ∑ r, (vandermondePoly (x r)).natDegree ≤ ∑ _r : Fin d, N :=
          sum_le_sum fun r _ => vandermondePoly_natDegree_le (x r)
      _ = d * N := by simp
  have hevalQ : ∀ t : K, Q.eval t = ∏ r, ∑ j : Fin (N + 1), x r j * t ^ (j : ℕ) := by
    intro t
    rw [hQ, eval_prod]
    exact prod_congr rfl fun r _ => vandermondePoly_eval (x r) t
  by_contra hall
  push Not at hall
  have hsub : ∀ m ∈ range (d * N + 1), (m : K) ∈ Q.roots.toFinset := by
    intro m hm
    rw [Multiset.mem_toFinset, mem_roots hQ0, IsRoot.def, hevalQ]
    exact hall m hm
  have hcard : (range (d * N + 1)).card ≤ Q.roots.toFinset.card :=
    card_le_card_of_injOn (fun m : ℕ => (m : K)) hsub
      (fun a _ b _ h => Nat.cast_injective h)
  have hroots : Q.roots.toFinset.card ≤ d * N :=
    (Multiset.toFinset_card_le _).trans ((card_roots' Q).trans hQdeg)
  rw [card_range] at hcard
  omega

end IsolatedPoints085

end
