/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/

module

public import IsolatedPoints085.ReidTaiFixed

/-!
# The diagonal `{p_a = p_b}` has codimension `m` (Lemma 6.1(1), tangent level)

Lemma 6.1(1) says that for `d ≥ 2` the big diagonal of `X^d` (`dim X = m`) has exact codimension
`m`. At the tangent level the component `{p_a = p_b}` is the subspace `{v : v_a = v_b}` of
`(K^m)^d`, the fixed space of the transposition `(a b)`; it has dimension `m(d - 1)`, so
codimension `m`.
-/

@[expose] public section

namespace IsolatedPoints085

open Equiv

/-- The fixed space of the transposition `(a b)` acting on `(K^m)^d` is `{v : v_a = v_b}`. -/
theorem mem_fixed_swap_iff (K : Type*) [Field K] {d m : ℕ} {a b : Fin d}
    (v : Fin d → Fin m → K) :
    v ∈ LinearMap.ker (LinearMap.funLeft K (Fin m → K) ⇑(swap a b) - LinearMap.id) ↔ v a = v b := by
  rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero, LinearMap.id_apply]
  constructor
  · intro h
    have h1 := congrFun h a
    simp only [LinearMap.funLeft_apply, swap_apply_left] at h1
    exact h1.symm
  · intro h
    funext r
    simp only [LinearMap.funLeft_apply]
    rcases eq_or_ne r a with rfl | hra
    · rw [swap_apply_left, h]
    rcases eq_or_ne r b with rfl | hrb
    · rw [swap_apply_right, h]
    · rw [swap_apply_of_ne_of_ne hra hrb]

/-- **Lemma 6.1(1)**, the diagonal: for `a ≠ b`, `{v ∈ (K^m)^d : v_a = v_b}` has dimension
`m(d - 1)`, hence codimension `m` in `(K^m)^d`. -/
theorem finrank_diagonal (K : Type*) [Field K] {d m : ℕ} {a b : Fin d} (hab : a ≠ b) :
    Module.finrank K (LinearMap.ker (LinearMap.funLeft K (Fin m → K) ⇑(swap a b) - LinearMap.id)) =
        m * (d - 1) ∧
      m * (d - 1) + m = Module.finrank K (Fin d → Fin m → K) := by
  have hd : 2 ≤ d := by
    have h1 := a.isLt
    have h2 := b.isLt
    have h3 : (a : ℕ) ≠ b := Fin.val_ne_of_ne hab
    omega
  constructor
  · rw [finrank_fixed_perm_action, parts_card_eq, (Perm.isCycle_swap hab).cycleType,
      Perm.card_support_swap hab]
    simp only [Multiset.card_singleton]
    congr 1
    omega
  · rw [Module.finrank_pi_fintype]
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin, Finset.sum_const,
      Finset.card_univ, smul_eq_mul]
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hd
    rw [show 2 + k - 1 = k + 1 by omega]
    ring

end IsolatedPoints085

end
