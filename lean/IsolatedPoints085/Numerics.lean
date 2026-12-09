/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/

module

public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Algebra.Order.Ring.Nat
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card

/-!
# Two counting bounds of the paper

* Lemma 4.4 bounds the number `s` of Galois conjugates of an abelian subvariety by
  `s ≤ |GL_{2g}(𝔽₃)| < 3^{4g²} = s_max(g)`. `card_GL_lt` proves `|GL_n(𝔽_q)| < q^{n²}` for
  `n ≥ 1`, and `card_GL_two_g_zmod_three_lt` the case `q = 3`, `n = 2g`. (The bound
  `s ≤ [K(A[3]) : K] ≤ |GL_{2g}(𝔽₃)|`, which uses Silverberg's theorem, is NOT formalized.)
* Lemma 2.2, Part 3 uses `δ(5g - 6, 3, e) = max(e + 1, 3e) = 3e` and
  `M(5g - 6, e) = C(5g - 6 + e, e) - 1 > 3e` for `g ≥ 2`, `e ≥ 1`.
-/

@[expose] public section

namespace IsolatedPoints085

/-- `|GL_n(𝔽_q)| < q^{n²}` for every finite field `𝔽_q` and every `n ≥ 1`. -/
theorem card_GL_lt {F : Type*} [Field F] [Fintype F] {n : ℕ} (hn : 0 < n) :
    Nat.card (GL (Fin n) F) < Fintype.card F ^ (n ^ 2) := by
  rw [Matrix.card_GL_field]
  have hq : 1 < Fintype.card F := Fintype.one_lt_card
  calc ∏ i : Fin n, (Fintype.card F ^ n - Fintype.card F ^ (i : ℕ))
      < ∏ _i : Fin n, Fintype.card F ^ n := by
        apply Finset.prod_lt_prod_of_nonempty₀
        · intro i _
          have : Fintype.card F ^ (i : ℕ) < Fintype.card F ^ n := Nat.pow_lt_pow_right hq i.isLt
          omega
        · intro i _
          have : 0 < Fintype.card F ^ (i : ℕ) := by positivity
          have : 0 < Fintype.card F ^ n := by positivity
          omega
        · exact ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    _ = Fintype.card F ^ (n ^ 2) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, sq]

/-- **Lemma 4.4**, the bound `|GL_{2g}(𝔽₃)| < 3^{4g²} = s_max(g)` for `g ≥ 1`. -/
theorem card_GL_two_g_zmod_three_lt {g : ℕ} (hg : 0 < g) :
    Nat.card (GL (Fin (2 * g)) (ZMod 3)) < 3 ^ (4 * g ^ 2) := by
  have h := card_GL_lt (F := ZMod 3) (n := 2 * g) (by omega)
  rwa [ZMod.card, show (2 * g) ^ 2 = 4 * g ^ 2 by ring] at h

theorem three_mul_add_two_le_choose (e : ℕ) (he : 1 ≤ e) : 3 * e + 2 ≤ Nat.choose (e + 4) 4 := by
  induction e with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · decide
    · have h1 := ih hk
      have h2 : 4 ≤ Nat.choose (k + 4) 3 :=
        calc 4 = Nat.choose 4 3 := by decide
          _ ≤ Nat.choose (k + 4) 3 := Nat.choose_le_choose 3 (by omega)
      have h3 : Nat.choose (k + 1 + 4) 4 = Nat.choose (k + 4) 3 + Nat.choose (k + 4) 4 :=
        Nat.choose_succ_succ (k + 4) 3
      omega

/-- **Lemma 2.2, Part 3**, the numerical step: for `g ≥ 2` and `e ≥ 1`,
`δ(5g - 6, 3, e) = max(e + 1, 3e) = 3e` and `M(5g - 6, e) = C(5g - 6 + e, e) - 1 > 3e`. -/
theorem lem_2_2_part3_numeric (g e : ℕ) (hg : 2 ≤ g) (he : 1 ≤ e) :
    max (e + 1) (3 * e) = 3 * e ∧ 3 * e < Nat.choose (5 * g - 6 + e) e - 1 := by
  refine ⟨max_eq_right (by omega), ?_⟩
  have h1 := three_mul_add_two_le_choose e he
  have h2 : Nat.choose (e + 4) 4 = Nat.choose (4 + e) e := by
    rw [add_comm e 4, Nat.choose_symm_add]
  have h3 : Nat.choose (4 + e) e ≤ Nat.choose (5 * g - 6 + e) e :=
    Nat.choose_le_choose e (by omega)
  omega

end IsolatedPoints085

end
