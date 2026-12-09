/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/

module

public import IsolatedPoints085.ChartCutout
public import IsolatedPoints085.Numerics

/-!
# Lemma 2.2, Part 3 on the chart `V_0`

For a smooth curve `C` of genus `g ≥ 2`, the tricanonical embedding `C ⊂ ℙ^{5g-6}` has
homogeneous ideal generated in degree `≤ 3` (cited: Mumford, Saint-Donat). With `N = 5g - 6`,
`σ = 3`, `d = e`, Part 2(b) gives cutout weight `max(e + 1, 3e) = 3e`, and the paper takes
`σ_C(g, e, D) = max(C(5g - 6 + e, e) - 1, D)`, which dominates `3e`, the number
`M(5g - 6, e)` of chart coordinates, and `D`.

`tricanonical_chart_cutout` proves this on `V_0`, taking as explicit hypotheses Brill's
equations (`hBrill`) and the degree-`≤ 3` cutout of the affine part of `C` (`hC`).
-/

@[expose] public section

namespace IsolatedPoints085

/-- Cutout weight is monotone in the degree bound. -/
theorem CutOutInWeightOn.mono {ι K : Type*} [Field K] {δ δ' : ℕ} {S : Set (ι → K)}
    (h : CutOutInWeightOn δ S) (hδ : δ ≤ δ') : CutOutInWeightOn δ' S := by
  obtain ⟨T, hT, rfl⟩ := h
  exact ⟨T, fun A hA => (hT A hA).trans hδ, rfl⟩

/-- **Lemma 2.2, Part 3** on the chart `V_0`. Let `g ≥ 2`, `e ≥ 1`, `D` be naturals,
`σ_C = max(C(5g - 6 + e, e) - 1, D)`, and let `K` be an algebraically closed field of
characteristic `0`. If the affine part of a projective locus in `ℙ^{5g-6}` (such as the
tricanonical curve `C ⊂ ℙ^{5g-6}`) is the zero set of a family `F` of polynomials of degree `≤ 3`
(`hC`), and Brill's equations hold for `Split_e(ℙ^{5g-6}) ∩ V_0` (`hBrill`), then the image of
`Sym^e C` in `V_0` satisfies `CutOutInWeight(σ_C)`; moreover the chart has `M(5g - 6, e) ≤ σ_C`
coordinates and `D ≤ σ_C`. -/
theorem tricanonical_chart_cutout {K : Type*} [Field K] [IsAlgClosed K] [CharZero K] {g e D : ℕ}
    (hg : 2 ≤ g) (he : 1 ≤ e)
    (hBrill : CutOutInWeightOn (e + 1)
      (Set.range (chowCoord (K := K) (N := 5 * g - 6) (d := e))))
    (F : Set (MvPolynomial (Fin (5 * g - 6)) K)) (hC : ∀ f ∈ F, f.totalDegree ≤ 3) :
    CutOutInWeightOn (max ((5 * g - 6 + e).choose e - 1) D) (symChart e F) ∧
      Nat.card (ChartIndex (5 * g - 6) e) ≤ max ((5 * g - 6 + e).choose e - 1) D ∧
      D ≤ max ((5 * g - 6 + e).choose e - 1) D := by
  obtain ⟨hδ, hM⟩ := lem_2_2_part3_numeric g e hg he
  refine ⟨(chart_cutout_weight_of_brill hBrill F hC).mono ?_, ?_, le_max_right _ _⟩
  · rw [show e * 3 = 3 * e by ring, hδ]
    exact hM.le.trans (le_max_left _ _)
  · rw [card_chartIndex]
    exact le_max_left _ _

end IsolatedPoints085

end
