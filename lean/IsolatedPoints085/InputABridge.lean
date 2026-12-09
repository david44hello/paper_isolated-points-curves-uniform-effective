/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/

module

public import IsolatedPoints085.TricanonicalAll
public import IsolatedPoints085.ChartCount
public import Mathlib.Computability.Ackermann
public import Mathlib.Data.Set.Card

/-!
# Theorem 3.1, Step 1: Lemma 2.2(3) meets the hypotheses of Input A on every chart

Step 1 of the proof of Theorem 3.1 applies Input A(a) ("Lang", of the cited archive) on each
Vandermonde chart `U_m` of `Sym^e C`: by Lemma 2.2(3) the image `X_m` of `Sym^e C` in `U_m` is cut
out in weight `σ_C = max(C(5g - 6 + e, e) - 1, D)` in `M = C(5g - 6 + e, e) - 1 ≤ σ_C` coordinates,
so the `K`-points of `X_m` lie in at most `B_Lang = ack 23 (σ_C + 1)` sets.

`thm_3_1_step1` proves exactly this, taking as explicit hypotheses Brill's equations (`hBrill`,
refereed), the degree-`≤ 3` cutout of the tricanonical curve (`hC`, refereed), and Input A(a)
specialized to the field, the degree bound `σ_C`, the dimension `M`, and the set `K` of rational
values (`hLang`, UNREFEREED — Alpöge and an anonymous collaborator, Dec 2026; `LangInput`, generic
in the property `P` attached to each set: irreducible in `X`, cut out in weight `B_Lang`,
dominating no variety of general type). The later steps of Theorem 3.1 (Abel–Jacobi maps,
Jacobians, Input B) are not formalized.
-/

@[expose] public section

namespace IsolatedPoints085

open MvPolynomial

/-- The points of `X ⊆ k^M` with all coordinates in `K` (the cited archive's `points`). -/
def points {k : Type*} {M : ℕ} (Kset : Set k) (X : Set (Fin M → k)) : Set (Fin M → k) :=
  {x ∈ X | ∀ i, x i ∈ Kset}

/-- Input A(a) ("Lang", UNREFEREED — Alpöge and an anonymous collaborator, Dec 2026), specialized
to one field `k`, one degree bound `σ`, one dimension `M`, and one set `K` of rational values: the
`K`-points of every `X ⊆ k^M` cut out in weight `σ` lie in the union of at most `ack 23 (σ + 1)`
sets `Z`, each with the property `P X Z`. -/
def LangInput {k : Type*} [Field k] (M σ : ℕ) (Kset : Set k)
    (P : Set (Fin M → k) → Set (Fin M → k) → Prop) : Prop :=
  ∀ X : Set (Fin M → k), CutOutInWeightOn σ X →
    ∃ 𝒵 : Set (Set (Fin M → k)), 𝒵.encard ≤ (ack 23 (σ + 1) : ℕ∞) ∧ points Kset X ⊆ ⋃₀ 𝒵 ∧
      ∀ Z ∈ 𝒵, P X Z

/-- The image of `Sym^d X` in the chart `U_m`, in the coordinates transported to `V_0` by `g_m`
(the set of `chart_cutout_weight_all`), for `X` the common zeros of the homogeneous family `G`. -/
def chartImage {k : Type*} [Field k] {N : ℕ} (d m : ℕ) (G : Set (MvPolynomial (Fin (N + 1)) k)) :
    Set (ChartIndex N d → k) :=
  {c | ∃ x : Fin d → Fin (N + 1) → k,
    (∀ r, ∑ j : Fin (N + 1), (m : k) ^ (j : ℕ) * x r j ≠ 0) ∧ (∀ r, ∀ F ∈ G, eval (x r) F = 0) ∧
    chowCoord (fun r i => x r i.succ / ∑ j : Fin (N + 1), (m : k) ^ (j : ℕ) * x r j) = c}

/-- **Theorem 3.1, Step 1**, given Brill's equations (`hBrill`, refereed), the degree-`≤ 3` cutout
of the tricanonical curve (`hC`, refereed), and Input A(a) (`hLang`, UNREFEREED). With
`M = C(5g - 6 + e, e) - 1` and `σ_C = max(M, D)`: `M ≤ σ_C`, and for a numbering `ε` of the chart
coordinates, on every chart `U_m` the `K`-points of the image of `Sym^e C` lie in the union of at
most `B_Lang = ack 23 (σ_C + 1)` sets with the property `P`. -/
theorem thm_3_1_step1 {k : Type*} [Field k] [IsAlgClosed k] [CharZero k] {g e D : ℕ} (hg : 2 ≤ g) (he : 1 ≤ e)
    (hBrill : CutOutInWeightOn (e + 1)
      (Set.range (chowCoord (K := k) (N := 5 * g - 6) (d := e))))
    (G : Set (MvPolynomial (Fin (5 * g - 6 + 1)) k)) (hC : ∀ F ∈ G, ∃ j ≤ 3, F.IsHomogeneous j)
    (Kset : Set k)
    (P : Set (Fin ((5 * g - 6 + e).choose e - 1) → k) →
      Set (Fin ((5 * g - 6 + e).choose e - 1) → k) → Prop)
    (hLang : LangInput ((5 * g - 6 + e).choose e - 1)
      (max ((5 * g - 6 + e).choose e - 1) D) Kset P) :
    (5 * g - 6 + e).choose e - 1 ≤ max ((5 * g - 6 + e).choose e - 1) D ∧
      ∃ ε : Fin ((5 * g - 6 + e).choose e - 1) ≃ ChartIndex (5 * g - 6) e, ∀ m : ℕ,
        ∃ 𝒵 : Set (Set (Fin ((5 * g - 6 + e).choose e - 1) → k)),
          𝒵.encard ≤ (ack 23 (max ((5 * g - 6 + e).choose e - 1) D + 1) : ℕ∞) ∧
          points Kset {x | x ∘ ε.symm ∈ chartImage e m G} ⊆ ⋃₀ 𝒵 ∧
          ∀ Z ∈ 𝒵, P {x | x ∘ ε.symm ∈ chartImage e m G} Z := by
  refine ⟨le_max_left _ _, ?_⟩
  let e1 : ChartIndex (5 * g - 6) e ≃ Fin ((5 * g - 6 + e).choose e - 1) :=
    (Finite.equivFin (ChartIndex (5 * g - 6) e)).trans (finCongr (card_chartIndex (5 * g - 6) e))
  refine ⟨e1.symm, fun m => hLang _ ?_⟩
  exact cutOutInWeightOn_equiv e1 (tricanonical_chart_cutout_all (D := D) hg he m hBrill G hC)

end IsolatedPoints085

end
