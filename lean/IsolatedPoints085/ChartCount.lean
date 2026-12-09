/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/

module

public import IsolatedPoints085.ChowChart
public import Mathlib.Data.Finsupp.Fin
public import Mathlib.Data.Finsupp.Multiset
public import Mathlib.Data.Sym.Card
public import Mathlib.SetTheory.Cardinal.NatCard
public import Mathlib.Data.Set.Card

/-!
# The number of chart coordinates: `M(N, d) = C(N + d, d) - 1` (Lemma 2.2)

Lemma 2.2 embeds `Sym^d(ℙ^N)` in `ℙ^{M(N,d)}` with `M(N, d) = C(N + d, d) - 1`; the chart `V_0`
has `M(N, d)` affine coordinates `c̃_γ`, `1 ≤ |γ| ≤ d`. Here: `Nat.card (ChartIndex N d) =
C(N + d, d) - 1`. Route: `{γ ∈ ℕ^N : |γ| ≤ d} ≃ {α ∈ ℕ^{N+1} : |α| = d}` (prepend `d - |γ|`),
which is `Sym (Fin (N + 1)) d` (multisets of size `d`), counted by `Sym.card_sym_eq_choose`.
-/

@[expose] public section

namespace IsolatedPoints085

open Finsupp

theorem degree_cons {N : ℕ} (y : ℕ) (s : Fin N →₀ ℕ) : (cons y s).degree = y + s.degree := by
  rw [degree_eq_sum, degree_eq_sum, Fin.sum_univ_succ, cons_zero]
  simp only [cons_succ]

/-- `{γ ∈ ℕ^N : |γ| ≤ d} ≃ {α ∈ ℕ^{N+1} : |α| = d}`, by `γ ↦ (d - |γ|, γ)`. -/
noncomputable def degLeEquivDegEq (N d : ℕ) :
    {γ : Fin N →₀ ℕ // γ.degree ≤ d} ≃ {α : Fin (N + 1) →₀ ℕ // α.degree = d} where
  toFun γ := ⟨cons (d - γ.1.degree) γ.1, by rw [degree_cons]; have := γ.2; omega⟩
  invFun α := ⟨tail α.1, by
    have h := α.2
    rw [← cons_tail α.1, degree_cons] at h
    omega⟩
  left_inv γ := by
    apply Subtype.ext
    simp only [tail_cons]
  right_inv α := by
    apply Subtype.ext
    have h := α.2
    rw [← cons_tail α.1, degree_cons] at h
    simp only
    rw [show d - (tail α.1).degree = α.1 0 by omega, cons_tail]

/-- `{α ∈ ℕ^{N+1} : |α| = d} ≃ Sym (Fin (N + 1)) d`, by `Finsupp.toMultiset`. -/
noncomputable def degEqEquivSym (n d : ℕ) :
    {α : Fin n →₀ ℕ // α.degree = d} ≃ Sym (Fin n) d :=
  Equiv.subtypeEquiv Multiset.toFinsupp.symm.toEquiv fun α => by
    simp [card_toMultiset, Finsupp.sum, degree_eq_sum, Finset.sum_subset (Finset.subset_univ α.support)]

theorem card_degree_le (N d : ℕ) :
    Nat.card {γ : Fin N →₀ ℕ // γ.degree ≤ d} = (N + d).choose d := by
  rw [Nat.card_congr ((degLeEquivDegEq N d).trans (degEqEquivSym (N + 1) d)),
    Nat.card_eq_fintype_card, Sym.card_sym_eq_choose, Fintype.card_fin]
  congr 1
  omega

/-- **Lemma 2.2**: the chart `V_0` of `ℙ^{M(N,d)}` has `M(N, d) = C(N + d, d) - 1` coordinates. -/
theorem card_chartIndex (N d : ℕ) : Nat.card (ChartIndex N d) = (N + d).choose d - 1 := by
  have h0 : (0 : Fin N →₀ ℕ) ∈ {γ : Fin N →₀ ℕ | γ.degree ≤ d} := by simp
  have hdiff : {γ : Fin N →₀ ℕ | γ.degree ≤ d} \ {0} =
      {γ : Fin N →₀ ℕ | 1 ≤ γ.degree ∧ γ.degree ≤ d} := by
    ext γ
    simp only [Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨Nat.one_le_iff_ne_zero.mpr fun h => h2 ?_, h1⟩
      exact (degree_eq_zero_iff γ).mp h
    · rintro ⟨h1, h2⟩
      refine ⟨h2, fun h => ?_⟩
      rw [h, map_zero] at h1
      omega
  have hcard := Set.ncard_sdiff_singleton_of_mem h0
  rw [hdiff] at hcard
  have e1 : Nat.card (ChartIndex N d) =
      Set.ncard {γ : Fin N →₀ ℕ | 1 ≤ γ.degree ∧ γ.degree ≤ d} :=
    (Nat.card_coe_set_eq _)
  have e2 : Set.ncard {γ : Fin N →₀ ℕ | γ.degree ≤ d} = (N + d).choose d := by
    rw [← Nat.card_coe_set_eq]
    exact card_degree_le N d
  rw [e1, hcard, e2]

end IsolatedPoints085

end
