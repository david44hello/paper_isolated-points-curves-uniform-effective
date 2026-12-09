/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/

module

public import IsolatedPoints085.InputABridge
public import IsolatedPoints085.RationalCover

/-!
# Theorem 3.1, Step 1, complete: the rational points of `Sym^e C` lie in few pieces

Combining `thm_3_1_step1` (Input A(a) applied on every chart) with `rational_cycle_chart` (every
rational cycle lies in the rational points of some chart `U_m`, `m ≤ e(5g - 6)`): every
`Gal(k/K)`-stable effective cycle of degree `e` on `C` lies in one of at most `B_Lang` pieces on one of
the `e(5g - 6) + 1` charts, so in at most `(e(5g - 6) + 1) · B_Lang` pieces in all.
-/

@[expose] public section

namespace IsolatedPoints085

open MvPolynomial

/-- **Theorem 3.1, Step 1** (complete), given Brill's equations (`hBrill`, refereed), the
degree-`≤ 3` cutout of the tricanonical curve `C ⊂ ℙ^{5g-6}` (`hC`, refereed), and Input A(a)
specialized to the field `k`, `σ_C`, `M`, and the rational values `K` (`hLang`, UNREFEREED —
Alpöge and an anonymous collaborator, Dec 2026). For an algebraically closed Galois extension `k/K`
of characteristic `0`, there are a numbering `ε` of the chart coordinates and, for each chart `m`,
a family `𝒵 m` of at most `ack 23 (σ_C + 1)` sets with the property `P`, such that every
`Gal(k/K)`-stable cycle `x^(1), …, x^(e)` on `C` lies in some chart `U_m` with `m ≤ e(5g - 6)`
(`ℓ_m(x^(r)) ≠ 0` for all `r`) and has its transported coordinates in a member of `𝒵 m`. -/
theorem thm_3_1_step1_cover {K k : Type*} [Field K] [Field k] [IsAlgClosed k] [CharZero k] [Algebra K k]
    [IsGalois K k] {g e D : ℕ} (hg : 2 ≤ g) (he : 1 ≤ e)
    (hBrill : CutOutInWeightOn (e + 1)
      (Set.range (chowCoord (K := k) (N := 5 * g - 6) (d := e))))
    (G : Set (MvPolynomial (Fin (5 * g - 6 + 1)) k)) (hC : ∀ F ∈ G, ∃ j ≤ 3, F.IsHomogeneous j)
    (P : Set (Fin ((5 * g - 6 + e).choose e - 1) → k) →
      Set (Fin ((5 * g - 6 + e).choose e - 1) → k) → Prop)
    (hLang : LangInput ((5 * g - 6 + e).choose e - 1)
      (max ((5 * g - 6 + e).choose e - 1) D) (Set.range (algebraMap K k)) P) :
    ∃ ε : Fin ((5 * g - 6 + e).choose e - 1) ≃ ChartIndex (5 * g - 6) e,
      ∃ 𝒵 : ℕ → Set (Set (Fin ((5 * g - 6 + e).choose e - 1) → k)),
        (∀ m, (𝒵 m).encard ≤ (ack 23 (max ((5 * g - 6 + e).choose e - 1) D + 1) : ℕ∞)) ∧
        (∀ m, ∀ Z ∈ 𝒵 m, P {v | v ∘ ε.symm ∈ chartImage e m G} Z) ∧
        ∀ x : Fin e → Fin (5 * g - 6 + 1) → k, (∀ r, x r ≠ 0) →
          (∀ r, ∀ F ∈ G, eval (x r) F = 0) →
          (∀ σ : k ≃ₐ[K] k, ∃ π : Equiv.Perm (Fin e), ∃ c : Fin e → k,
            ∀ r, c r ≠ 0 ∧ ∀ i, σ (x r i) = c r * x (π r) i) →
          ∃ m ∈ Finset.range (e * (5 * g - 6) + 1),
            (∀ r, ∑ j : Fin (5 * g - 6 + 1), (m : k) ^ (j : ℕ) * x r j ≠ 0) ∧
            (fun i => chowCoord
              (fun r i' => x r i'.succ / ∑ j : Fin (5 * g - 6 + 1), (m : k) ^ (j : ℕ) * x r j)
              (ε i)) ∈ ⋃₀ 𝒵 m := by
  obtain ⟨-, ε, hε⟩ := thm_3_1_step1 (D := D) hg he hBrill G hC _ P hLang
  choose 𝒵 h𝒵card h𝒵cover h𝒵P using hε
  refine ⟨ε, 𝒵, h𝒵card, h𝒵P, fun x hx hxG hstab => ?_⟩
  obtain ⟨m, hm, hℓ, hrat⟩ := rational_cycle_chart (K := K) x hx hstab
  refine ⟨m, hm, hℓ, h𝒵cover m ⟨?_, fun i => hrat (ε i)⟩⟩
  refine ⟨x, hℓ, hxG, ?_⟩
  funext γ
  simp

end IsolatedPoints085

end
