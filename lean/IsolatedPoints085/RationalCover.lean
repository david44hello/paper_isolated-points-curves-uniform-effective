/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/

module

public import IsolatedPoints085.VandermondeCover
public import IsolatedPoints085.ChowGalois

/-!
# Every rational cycle lies in the rational points of some chart (Lemma 2.2 and Theorem 3.1, Step 1)

Let `L/K` be Galois of characteristic `0`, and let `x^(1), …, x^(d) ∈ L^{N+1} \ {0}` be the points of
a `K`-rational cycle in `ℙ^N`: every `σ ∈ Gal(L/K)` permutes the projective points,
`σ(x^(r)) = c_r · x^(π r)` with `c_r ≠ 0`. Then some Vandermonde chart `U_m`, `m ≤ dN`, contains
the cycle, and its transported coordinates `c̃_γ(y')`, `y'^(r)_i = x^(r)_{i+1} / ℓ_m(x^(r))`, all
lie in `K`.
-/

@[expose] public section

namespace IsolatedPoints085

/-- **Lemma 2.2(2)(a) with (1)**: a `Gal(L/K)`-stable projective cycle lies in some chart `U_m`,
`m ≤ dN`, and has `K`-rational transported chart coordinates there. -/
theorem rational_cycle_chart {K L : Type*} [Field K] [Field L] [CharZero L] [Algebra K L]
    [IsGalois K L] {N d : ℕ} (x : Fin d → Fin (N + 1) → L) (hx : ∀ r, x r ≠ 0)
    (hstab : ∀ σ : L ≃ₐ[K] L, ∃ π : Equiv.Perm (Fin d), ∃ c : Fin d → L,
      ∀ r, c r ≠ 0 ∧ ∀ i, σ (x r i) = c r * x (π r) i) :
    ∃ m ∈ Finset.range (d * N + 1), (∀ r, ∑ j : Fin (N + 1), (m : L) ^ (j : ℕ) * x r j ≠ 0) ∧
      ∀ γ, chowCoord (fun r i => x r i.succ / ∑ j : Fin (N + 1), (m : L) ^ (j : ℕ) * x r j) γ ∈
        Set.range (algebraMap K L) := by
  obtain ⟨m, hm, hprod⟩ := vandermonde_chart_cover x hx
  have hℓ : ∀ r, ∑ j : Fin (N + 1), (m : L) ^ (j : ℕ) * x r j ≠ 0 := by
    intro r
    have h := (Finset.prod_ne_zero_iff.mp hprod) r (Finset.mem_univ r)
    simpa only [mul_comm] using h
  refine ⟨m, hm, hℓ, (chowCoord_rational_iff _).mpr fun σ => ?_⟩
  obtain ⟨π, c, hc⟩ := hstab σ
  refine ⟨π, fun r i => ?_⟩
  have hσℓ : σ (∑ j : Fin (N + 1), (m : L) ^ (j : ℕ) * x r j) =
      c r * ∑ j : Fin (N + 1), (m : L) ^ (j : ℕ) * x (π r) j := by
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, map_pow, map_natCast, (hc r).2 j]
    ring
  rw [map_div₀, (hc r).2 i.succ, hσℓ, mul_div_mul_left _ _ (hc r).1]

end IsolatedPoints085

end
