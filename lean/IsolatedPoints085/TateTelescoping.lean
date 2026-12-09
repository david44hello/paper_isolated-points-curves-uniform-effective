/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/

module

public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Tate's telescoping (Appendix A, proof of Lemma 4.2)

The proof of Lemma 4.2 ends with Tate's telescoping: writing `h_k = h([2^k] P)`, the bounds
`-c₋ ≤ h_{k+1} - 4 h_k ≤ c₊` for all `k ≥ 0` give, after multiplying by `4^{-(k+1)}` and summing,
`-c₋/3 ≤ ĥ(P) - h(P) ≤ c₊/3`, where `ĥ(P) = lim_k 4^{-k} h_k`. `tate_telescoping` proves this for an
arbitrary real sequence, including the existence of the limit.
-/

@[expose] public section

namespace IsolatedPoints085

open Filter Topology

/-- **Tate's telescoping** (Appendix A, proof of Lemma 4.2). If a real sequence satisfies
`-c₋ ≤ h_{k+1} - 4 h_k ≤ c₊` for every `k`, then `h_k / 4^k` converges to a limit `L` with
`-c₋/3 ≤ L - h_0 ≤ c₊/3`. -/
theorem tate_telescoping (h : ℕ → ℝ) {cm cp : ℝ}
    (hb : ∀ k, -cm ≤ h (k + 1) - 4 * h k ∧ h (k + 1) - 4 * h k ≤ cp) :
    ∃ L : ℝ, Tendsto (fun k => h k / 4 ^ k) atTop (𝓝 L) ∧ -cm / 3 ≤ L - h 0 ∧ L - h 0 ≤ cp / 3 := by
  let g : ℕ → ℝ := fun k => (1 / 4 : ℝ) ^ (k + 1)
  have hg : HasSum g (1 / 3) := by
    have h1 := (hasSum_geometric_of_lt_one (r := (1 / 4 : ℝ)) (by norm_num) (by norm_num)).mul_left
      (1 / 4)
    convert h1 using 1
    · funext k
      simp only [g]
      ring
    · norm_num
  let δ : ℕ → ℝ := fun k => h (k + 1) / 4 ^ (k + 1) - h k / 4 ^ k
  have hδ : ∀ k, δ k = (h (k + 1) - 4 * h k) * g k := by
    intro k
    simp only [δ, g]
    rw [div_pow, one_pow]
    field_simp
    ring
  have hlo : ∀ k, -cm * g k ≤ δ k := fun k => by
    rw [hδ]
    exact mul_le_mul_of_nonneg_right (hb k).1 (by positivity)
  have hhi : ∀ k, δ k ≤ cp * g k := fun k => by
    rw [hδ]
    exact mul_le_mul_of_nonneg_right (hb k).2 (by positivity)
  have hsum : Summable δ := by
    have hs1 : Summable (fun k => δ k + cm * g k) :=
      Summable.of_nonneg_of_le (fun k => by linarith [hlo k]) (fun k => by linarith [hhi k])
        (hg.summable.mul_left (cp + cm))
    have hs2 := hs1.sub (hg.summable.mul_left cm)
    simpa using hs2
  refine ⟨∑' k, δ k + h 0, ?_, ?_, ?_⟩
  · have htel : ∀ n, ∑ k ∈ Finset.range n, δ k = h n / 4 ^ n - h 0 := by
      intro n
      simp only [δ]
      rw [Finset.sum_range_sub (fun k => h k / 4 ^ k)]
      simp
    refine ((hsum.hasSum.tendsto_sum_nat).add_const (h 0)).congr fun n => ?_
    rw [htel]
    ring
  · have := hasSum_le hlo (hg.mul_left (-cm)) hsum.hasSum
    linarith
  · have := hasSum_le hhi hsum.hasSum (hg.mul_left cp)
    linarith

end IsolatedPoints085

end
