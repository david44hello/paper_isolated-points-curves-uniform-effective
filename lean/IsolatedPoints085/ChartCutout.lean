/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/

module

public import IsolatedPoints085.PowerSumDegree
public import IsolatedPoints085.ChartCount
public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.SetTheory.Cardinal.NatCard

/-!
# Lemma 2.2, Part 2(b) on the chart `V_0`, given Brill's equations only

`chart_cutout_weight` took two hypotheses: Brill's equations for `Split_d ∩ V_0` (a cited
classical result, Step 2(a)) and the degree bound `PowerSumDegreeBound` (Step 2(b)). The latter
is now proved (`powerSumDegreeBound`), so only Brill's equations remain as a named input.
-/

@[expose] public section

namespace IsolatedPoints085

/-- **Lemma 2.2, Part 2(b)** on the chart `V_0`, in cutout-weight form. Let `K` be an algebraically
closed field of characteristic `0` and let `X ∩ {x_0 ≠ 0} ⊆ K^N` be the zero set of a family `F`
of polynomials of total degree `≤ σ`. If `Split_d ∩ V_0` is cut out in degree `≤ d + 1` (Brill's
equations), then the image of `Sym^d X` in `V_0` is cut out in degree `≤ max(d + 1, dσ)`. -/
theorem chart_cutout_weight_of_brill {K : Type*} [Field K] [IsAlgClosed K] [CharZero K] {N d σ : ℕ}
    (hBrill : CutOutInWeightOn (d + 1) (Set.range (chowCoord (K := K) (N := N) (d := d))))
    (F : Set (MvPolynomial (Fin N) K)) (hF : ∀ f ∈ F, f.totalDegree ≤ σ) :
    CutOutInWeightOn (max (d + 1) (d * σ)) (symChart d F) :=
  chart_cutout_weight hBrill (powerSumDegreeBound K N d) F hF

/-- The chart `V_0` has finitely many coordinates `c̃_γ`. -/
instance chartIndex_finite (N d : ℕ) : Finite (ChartIndex N d) :=
  (Set.Finite.subset (Finsupp.finite_of_degree_le (σ := Fin N) d)
    (show {γ : Fin N →₀ ℕ | 1 ≤ γ.degree ∧ γ.degree ≤ d} ⊆ {f | f.degree ≤ d} from
      fun _ h => h.2)).to_subtype

/-- Cutout weight is invariant under renaming the coordinates by a bijection `e : ι ≃ ι'`. -/
theorem cutOutInWeightOn_equiv {ι ι' K : Type*} [Field K] (e : ι ≃ ι') {δ : ℕ}
    {S : Set (ι → K)} (hS : CutOutInWeightOn δ S) :
    CutOutInWeightOn δ {x : ι' → K | x ∘ e ∈ S} := by
  obtain ⟨T, hTdeg, rfl⟩ := hS
  refine ⟨MvPolynomial.renameEquiv K e '' T, ?_, ?_⟩
  · rintro _ ⟨A, hA, rfl⟩
    rw [MvPolynomial.totalDegree_renameEquiv]
    exact hTdeg A hA
  · ext x
    simp only [Set.mem_ofPred_eq, Set.mem_image, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂]
    refine forall₂_congr fun A _ => ?_
    rw [MvPolynomial.renameEquiv_apply, MvPolynomial.eval_rename]

/-- **Lemma 2.2, Part 2(b)** on the chart `V_0`, in the cited archive's literal form: the
`M(N, d) = C(N + d, d) - 1` chart coordinates numbered `0, …, M(N, d) - 1` (the archive's
`CutOutInWeight` is `CutOutInWeightOn` with `ι = Fin M`). Given Brill's equations, there is a
numbering `e` of the chart coordinates under which the image of `Sym^d X` is cut out in degree
`≤ max(d + 1, dσ)`. -/
theorem chart_cutout_weight_fin {K : Type*} [Field K] [IsAlgClosed K] [CharZero K] {N d σ : ℕ}
    (hBrill : CutOutInWeightOn (d + 1) (Set.range (chowCoord (K := K) (N := N) (d := d))))
    (F : Set (MvPolynomial (Fin N) K)) (hF : ∀ f ∈ F, f.totalDegree ≤ σ) :
    ∃ e : Fin ((N + d).choose d - 1) ≃ ChartIndex N d,
      CutOutInWeightOn (max (d + 1) (d * σ))
        {x : Fin ((N + d).choose d - 1) → K | x ∘ e.symm ∈ symChart d F} := by
  let e1 : ChartIndex N d ≃ Fin ((N + d).choose d - 1) :=
    (Finite.equivFin (ChartIndex N d)).trans (finCongr (card_chartIndex N d))
  exact ⟨e1.symm, cutOutInWeightOn_equiv e1 (chart_cutout_weight_of_brill hBrill F hF)⟩

end IsolatedPoints085

end
