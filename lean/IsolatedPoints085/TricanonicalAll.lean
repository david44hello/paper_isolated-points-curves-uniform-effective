/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/

module

public import IsolatedPoints085.ChartsAll
public import IsolatedPoints085.TricanonicalChart

/-!
# Lemma 2.2, Part 3 on every chart `U_m`

The form of `tricanonical_chart_cutout` for every Vandermonde chart `U_m` (coordinates transported
to `V_0` by `g_m`, as in `chart_cutout_weight_all`).
-/

@[expose] public section

namespace IsolatedPoints085

open MvPolynomial

/-- **Lemma 2.2, Part 3**, every chart. Let `g ≥ 2`, `e ≥ 1`, `D`, `m` be naturals and
`σ_C = max(C(5g - 6 + e, e) - 1, D)`. If the tricanonical curve `C ⊂ ℙ^{5g-6}` is the common
zero set of a family `G` of homogeneous polynomials of degree `≤ 3` (`hC`), and Brill's
equations hold (`hBrill`), then the image of `Sym^e C` in the chart `U_m` (in the coordinates
transported by `g_m`) satisfies `CutOutInWeight(σ_C)`. -/
theorem tricanonical_chart_cutout_all {K : Type*} [Field K] [IsAlgClosed K] [CharZero K] {g e D : ℕ}
    (hg : 2 ≤ g) (he : 1 ≤ e) (m : ℕ)
    (hBrill : CutOutInWeightOn (e + 1)
      (Set.range (chowCoord (K := K) (N := 5 * g - 6) (d := e))))
    (G : Set (MvPolynomial (Fin (5 * g - 6 + 1)) K)) (hC : ∀ F ∈ G, ∃ k ≤ 3, F.IsHomogeneous k) :
    CutOutInWeightOn (max ((5 * g - 6 + e).choose e - 1) D)
      {c | ∃ x : Fin e → Fin (5 * g - 6 + 1) → K,
        (∀ r, ∑ j : Fin (5 * g - 6 + 1), (m : K) ^ (j : ℕ) * x r j ≠ 0) ∧
        (∀ r, ∀ F ∈ G, eval (x r) F = 0) ∧
        chowCoord (fun r i => x r i.succ / ∑ j : Fin (5 * g - 6 + 1), (m : K) ^ (j : ℕ) * x r j) = c} := by
  obtain ⟨hδ, hM⟩ := lem_2_2_part3_numeric g e hg he
  refine (chart_cutout_weight_all m hBrill G hC).mono ?_
  rw [show e * 3 = 3 * e by ring, hδ]
  exact hM.le.trans (le_max_left _ _)

end IsolatedPoints085

end
