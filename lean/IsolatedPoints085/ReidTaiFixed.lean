/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/

module

public import Mathlib.Algebra.Module.Equiv.Basic
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Fixed space of a stabilizer element on `T_p X^d`: zero pseudo-reflections (Lemma 6.1(1)–(2))

At a point `p ∈ X^d` of a smooth variety `X` of dimension `m`, an element `τ` of the stabilizer
`G_p ⊆ S_d` acts on `T_p X^d = (k^m)^d` by permuting the `d` summands. We model this action as
`v ↦ v ∘ τ` on `Fin d → (Fin m → K)` (`LinearMap.funLeft`), and its fixed space as
`ker (τ - 1)`. Write `c` for the number of cycles of `τ` on `{1, …, d}`, fixed points
included (`τ.partition.parts.card`; the parts are the cycle lengths `ℓ₁, …, ℓ_c`, summing to `d`).

* `nat_card_quotient_sameCycle` — the `⟨τ⟩`-orbits on `Fin d` number exactly `c`.
* `finrank_fixed_perm_action` — (Lemma 6.1(1)) the `1`-eigenspace has dimension `m c`.
* `parts_card_lt_of_ne_one` — (Lemma 6.1(2)) `τ ≠ 1` has `c ≤ d - 1` cycles (stated as `c < d`).
* `finrank_fixed_add_codim` — `codim (T_p X^d)^τ = m (d - c)`.
* `finrank_fixed_add_le_of_ne_one` — for `τ ≠ 1`, `codim (T_p X^d)^τ ≥ m`.
* `no_pseudoReflection_perm_action` — for `m ≥ 2` and `τ ≠ 1`, the codimension is `≥ 2`,
  so `τ` is not a pseudo-reflection.
-/

@[expose] public section

namespace IsolatedPoints085

open Equiv Equiv.Perm

/-- A function invariant under `τ` is constant on each cycle of `τ`. -/
theorem eq_of_sameCycle_of_invariant {d : ℕ} (τ : Perm (Fin d)) {M : Type*} {v : Fin d → M}
    (hv : ∀ r, v (τ r) = v r) {x y : Fin d} (h : τ.SameCycle x y) : v x = v y := by
  obtain ⟨i, rfl⟩ := h
  have H : ∀ (i : ℤ) (x : Fin d), v ((τ ^ i) x) = v x := fun i =>
    Int.induction_on i (fun x => by simp)
      (fun i ih x => by rw [zpow_add_one, Perm.mul_apply, ih, hv])
      (fun i ih x => by
        rw [zpow_sub_one, Perm.mul_apply, ih]
        simpa using (hv (τ⁻¹ x)).symm)
  exact (H i x).symm

/-- Number of parts of the cycle partition: cycles of length `≥ 2` plus fixed points. -/
theorem parts_card_eq {d : ℕ} (τ : Perm (Fin d)) :
    Multiset.card τ.partition.parts = Multiset.card τ.cycleType + (d - τ.support.card) := by
  rw [parts_partition, Multiset.card_add, Multiset.card_replicate, Fintype.card_fin]

/-- Each cycle of length `≥ 2` uses at least two moved points. -/
theorem card_cycleType_mul_two_le {d : ℕ} (τ : Perm (Fin d)) :
    Multiset.card τ.cycleType * 2 ≤ τ.support.card := by
  rw [← sum_cycleType]
  have h := Multiset.card_nsmul_le_sum (s := τ.cycleType) (a := 2)
    (fun x hx => two_le_of_mem_cycleType hx)
  rwa [smul_eq_mul] at h

/-- The image of the moved points under `cycleOf` is the set of cycle factors. -/
theorem image_cycleOf_support {d : ℕ} (τ : Perm (Fin d)) :
    τ.support.image τ.cycleOf = τ.cycleFactorsFinset := by
  ext c
  rw [Finset.mem_image]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact cycleOf_mem_cycleFactorsFinset_iff.2 hx
  · intro hc
    obtain ⟨a, ha⟩ := ((mem_cycleFactorsFinset_iff.1 hc).1).nonempty_support
    exact ⟨a, mem_cycleFactorsFinset_support_le hc ha, (cycle_is_cycleOf ha hc).symm⟩

/-- **Orbit count.** The cycles of `τ` on `Fin d`, fixed points included, number exactly
`τ.partition.parts.card`. -/
theorem nat_card_quotient_sameCycle {d : ℕ} (τ : Perm (Fin d)) :
    Nat.card (Quotient (SameCycle.setoid τ)) = Multiset.card τ.partition.parts := by
  set ψ : Fin d → Fin d ⊕ Perm (Fin d) :=
    fun x => if τ x = x then Sum.inl x else Sum.inr (τ.cycleOf x) with hψ_def
  have hψ : ∀ x y, ψ x = ψ y ↔ τ.SameCycle x y := by
    intro x y
    simp only [hψ_def]
    split_ifs with hx hy hy
    · rw [Sum.inl.injEq]
      exact ⟨fun h => by subst h; exact SameCycle.refl _ _, fun h => h.eq_of_left hx⟩
    · exact ⟨fun h => by simp at h,
        fun h => by obtain rfl := h.eq_of_left hx; exact absurd hx hy⟩
    · exact ⟨fun h => by simp at h,
        fun h => by obtain rfl := h.eq_of_right hy; exact absurd hy hx⟩
    · rw [Sum.inr.injEq]
      constructor
      · intro h
        have hy' : y ∈ (τ.cycleOf y).support :=
          mem_support_cycleOf_iff.2 ⟨SameCycle.refl _ _, mem_support.2 hy⟩
        rw [← h] at hy'
        exact (mem_support_cycleOf_iff.1 hy').1
      · exact fun h => h.cycleOf_eq
  have hker : Setoid.ker ψ = SameCycle.setoid τ := Setoid.ext fun x y => hψ x y
  have hrange : Set.range ψ = ↑(Finset.univ.image ψ) := by simp
  rw [← hker, Nat.card_congr (Setoid.quotientKerEquivRange ψ), hrange, Nat.card_coe_set_eq,
    Set.ncard_coe_finset]
  -- split `Fin d` into fixed and moved points
  have hsplit : Finset.univ.image ψ =
      (Finset.univ.filter fun x => τ x = x).image Sum.inl ∪
        (τ.support.image τ.cycleOf).image Sum.inr := by
    conv_lhs => rw [← Finset.filter_union_filter_not_eq (p := fun x => τ x = x) Finset.univ]
    rw [Finset.image_union, Finset.image_image]
    congr 1
    · exact Finset.image_congr fun x hx => by
        have hx' : τ x = x := by simpa using hx
        simp [hψ_def, hx']
    · have hsupp : (Finset.univ.filter fun x => ¬τ x = x) = τ.support := by
        ext x; simp [mem_support]
      rw [hsupp]
      exact Finset.image_congr fun x hx => by
        have hx' : τ x ≠ x := mem_support.1 (Finset.mem_coe.1 hx)
        simp [hψ_def, hx']
  have hdisj : Disjoint ((Finset.univ.filter fun x => τ x = x).image (Sum.inl : Fin d → _))
      ((τ.support.image τ.cycleOf).image Sum.inr) := by
    rw [Finset.disjoint_left]
    intro z h1 h2
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 h1
    obtain ⟨b, -, hb⟩ := Finset.mem_image.1 h2
    simp at hb
  have hfix : (Finset.univ.filter fun x => τ x = x).card + τ.support.card = d := by
    have hsupp : (Finset.univ.filter fun x => ¬τ x = x) = τ.support := by
      ext x; simp [mem_support]
    have := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin d))) (fun x => τ x = x)
    rwa [hsupp, Finset.card_univ, Fintype.card_fin] at this
  have hcyc : τ.cycleFactorsFinset.card = Multiset.card τ.cycleType := by
    rw [cycleType_def, Multiset.card_map, Finset.card_def]
  rw [hsplit, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ Sum.inl_injective,
    Finset.card_image_of_injective _ Sum.inr_injective, image_cycleOf_support, hcyc,
    parts_card_eq]
  omega

/-- **Lemma 6.1(1), fixed-space dimension.** For `τ ∈ S_d` acting on `(K^m)^d` by permuting the
`d` summands, the fixed space (the `1`-eigenspace) has dimension `m c`, where `c` is the number
of cycles of `τ`, fixed points included. -/
theorem finrank_fixed_perm_action (K : Type*) [Field K] {d : ℕ} (m : ℕ) (τ : Perm (Fin d)) :
    Module.finrank K (LinearMap.ker (LinearMap.funLeft K (Fin m → K) ⇑τ - LinearMap.id)) =
      m * Multiset.card τ.partition.parts := by
  classical
  let π : Fin d → Quotient (SameCycle.setoid τ) := Quotient.mk _
  let L : (Quotient (SameCycle.setoid τ) → Fin m → K) →ₗ[K] (Fin d → Fin m → K) :=
    LinearMap.funLeft K (Fin m → K) π
  have hL : Function.Injective L :=
    LinearMap.funLeft_injective_of_surjective _ _ π Quotient.mk_surjective
  have hrange : LinearMap.range L =
      LinearMap.ker (LinearMap.funLeft K (Fin m → K) ⇑τ - LinearMap.id) := by
    ext v
    rw [LinearMap.mem_range, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply,
      sub_eq_zero]
    constructor
    · rintro ⟨f, rfl⟩
      funext r
      exact congrArg f (Quotient.sound (sameCycle_apply_left.2 (SameCycle.refl _ _)))
    · intro hv
      have hv' : ∀ r, v (τ r) = v r := fun r => congrFun hv r
      exact ⟨Quotient.lift v fun a b h => eq_of_sameCycle_of_invariant τ hv' h, rfl⟩
  rw [← hrange, LinearMap.finrank_range_of_inj hL, Module.finrank_pi_fintype]
  simp only [Module.finrank_fin_fun, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  rw [← Nat.card_eq_fintype_card, nat_card_quotient_sameCycle, mul_comm]

/-- **Lemma 6.1(2), cycle count.** A permutation `τ ≠ 1` of `{1, …, d}` has at most `d - 1`
cycles, fixed points included (`c < d`). -/
theorem parts_card_lt_of_ne_one {d : ℕ} {τ : Perm (Fin d)} (hτ : τ ≠ 1) :
    Multiset.card τ.partition.parts < d := by
  have hk : 0 < Multiset.card τ.cycleType :=
    Multiset.card_pos.2 fun h => hτ (cycleType_eq_zero.1 h)
  have h2k := card_cycleType_mul_two_le τ
  have hs : τ.support.card ≤ d := by simpa using τ.support.card_le_univ
  rw [parts_card_eq]
  omega

/-- **Codimension of the fixed space**: `dim (T_p X^d)^τ + m (d - c) = dim T_p X^d`. -/
theorem finrank_fixed_add_codim (K : Type*) [Field K] {d : ℕ} (m : ℕ) (τ : Perm (Fin d)) :
    Module.finrank K (LinearMap.ker (LinearMap.funLeft K (Fin m → K) ⇑τ - LinearMap.id)) +
        m * (d - Multiset.card τ.partition.parts) =
      Module.finrank K (Fin d → Fin m → K) := by
  have hc : Multiset.card τ.partition.parts ≤ d := by
    have h2k := card_cycleType_mul_two_le τ
    have hs : τ.support.card ≤ d := by simpa using τ.support.card_le_univ
    rw [parts_card_eq]
    omega
  rw [finrank_fixed_perm_action, ← Nat.mul_add, Nat.add_sub_cancel' hc,
    Module.finrank_pi_fintype]
  simp only [Module.finrank_fin_fun, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, mul_comm]

/-- **Lemma 6.1(1)–(2), codimension bound.** For `τ ≠ 1`, the fixed space of `τ` on `(K^m)^d`
has codimension at least `m`. -/
theorem finrank_fixed_add_le_of_ne_one (K : Type*) [Field K] {d : ℕ} (m : ℕ)
    {τ : Perm (Fin d)} (hτ : τ ≠ 1) :
    Module.finrank K (LinearMap.ker (LinearMap.funLeft K (Fin m → K) ⇑τ - LinearMap.id)) + m ≤
      Module.finrank K (Fin d → Fin m → K) := by
  rw [← finrank_fixed_add_codim K m τ]
  have hc := parts_card_lt_of_ne_one hτ
  exact Nat.add_le_add_left (Nat.le_mul_of_pos_right m (by omega)) _

/-- **Lemma 6.1(1), zero pseudo-reflections.** For `m ≥ 2` and `τ ≠ 1`, the fixed space of `τ`
on `(K^m)^d` has codimension at least `2`; in particular `τ` is not a pseudo-reflection
(a pseudo-reflection fixes a hyperplane, i.e. has codimension exactly `1`). -/
theorem no_pseudoReflection_perm_action (K : Type*) [Field K] {d m : ℕ} (hm : 2 ≤ m)
    {τ : Perm (Fin d)} (hτ : τ ≠ 1) :
    Module.finrank K (LinearMap.ker (LinearMap.funLeft K (Fin m → K) ⇑τ - LinearMap.id)) + 2 ≤
        Module.finrank K (Fin d → Fin m → K) ∧
      Module.finrank K (LinearMap.ker (LinearMap.funLeft K (Fin m → K) ⇑τ - LinearMap.id)) + 1 ≠
        Module.finrank K (Fin d → Fin m → K) := by
  have h := finrank_fixed_add_le_of_ne_one K m hτ
  omega

end IsolatedPoints085

end
