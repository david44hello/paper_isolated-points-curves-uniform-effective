/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/

module

public import IsolatedPoints085.ChowRational
public import IsolatedPoints085.ChowInjective
public import Mathlib.FieldTheory.Galois.Infinite

/-!
# `K`-rational cycles are exactly the cycles with `K`-rational coordinates (Lemma 2.2, Part 1)

For a Galois extension `L/K` (finite or infinite) of characteristic `0`, a cycle
`y^(1), …, y^(d)` with points in `L^N` has all chart coordinates `c̃_γ(y)` in `K` if and only if
every automorphism of `L` over `K` permutes its points. The direction `⇐` is the paper's
"sending `K`-rational effective `0`-cycles to `K`-rational points"; `⇒` uses the injectivity
`chowCoord_eq_iff_perm`.
-/

@[expose] public section

namespace IsolatedPoints085

/-- **Lemma 2.2(1)**, rationality on the chart `V_0`, for a Galois extension `L/K` of
characteristic `0`: the chart coordinates of the cycle `y` lie in `K` if and only if the cycle is
stable under `Gal(L/K)`. -/
theorem chowCoord_rational_iff {K L : Type*} [Field K] [Field L] [CharZero L] [Algebra K L]
    [IsGalois K L] {N d : ℕ} (y : Fin d → Fin N → L) :
    (∀ γ, chowCoord y γ ∈ Set.range (algebraMap K L)) ↔
      ∀ σ : L ≃ₐ[K] L, ∃ π : Equiv.Perm (Fin d), ∀ r j, σ (y r j) = y (π r) j := by
  constructor
  · intro hK σ
    have hfix : ∀ γ, σ (chowCoord y γ) = chowCoord y γ := fun γ =>
      (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mp (hK γ) σ
    have heq : chowCoord y = chowCoord (fun r j => σ (y r j)) := by
      funext γ
      have h1 := chowCoord_map (σ : L →+* L) y γ
      simp only [RingHom.coe_coe] at h1
      rw [h1, hfix]
    obtain ⟨π, hπ⟩ := (chowCoord_eq_iff_perm y _).mp heq
    exact ⟨π, fun r j => by simpa using congrFun (congrFun hπ r) j⟩
  · intro hstab γ
    rw [InfiniteGalois.mem_range_algebraMap_iff_fixed]
    intro σ
    obtain ⟨π, hπ⟩ := hstab σ
    exact chowCoord_fixed y σ π hπ γ

end IsolatedPoints085

end
