/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/

module

public import IsolatedPoints085.ReidTaiFixed
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.Logic.Equiv.Fin.Rotate
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith

/-!
# The exact Reid–Tai age of a stabilizer element (Lemma 6.1(2))

An element `τ ∈ S_d` with cycle lengths `ℓ₁, …, ℓ_c` (fixed points included) acts on
`T_p X^d = (ℂ^m)^d` by permuting the `d` summands: the permutation `(r, j) ↦ (τ r, j)` of
`Fin d × Fin m`. Its eigenvalues are `e^{2πiθ}` with normalized angles `θ ∈ [0, 1)`, and the
age is `age(τ) = ∑ θ`.

* `charpoly_permMatrix_eq_prod` — `charpoly(P_σ) = ∏_{cycles} (X^ℓ - 1)`.
* `charpoly_permMatrix_prodCongrLeft` — on `(K^m)^d` the characteristic polynomial is the
  `m`-th power.
* `reidTai_eigenvalues` — the eigenvalue multiset is `{e^{2πiθ} : θ ∈ reidTaiAngles τ m}`, where
  `reidTaiAngles τ m` lists `r/ℓ` (`0 ≤ r < ℓ`) for each cycle length `ℓ`, `m` times;
  `reidTaiAngles_mem` — all these angles lie in `[0, 1)`.
* `reidTai_age` — `age(τ) = ∑ θ = m (d - c) / 2`; `reidTai_age_ge` — for `τ ≠ 1` the age is
  `≥ m/2`, hence `≥ 1` for `m ≥ 2` and `> 1` for `m ≥ 3`.
-/

@[expose] public section

namespace IsolatedPoints085

open Polynomial

section PermCharpoly

open Polynomial Matrix

universe u

private lemma finRotate_val (m : ℕ) (x : Fin (m + 2)) :
    (finRotate (m + 2) x : ℕ) = if x = Fin.last (m + 1) then 0 else (x : ℕ) + 1 :=
  coe_finRotate (n := m + 1) x

private lemma finRotate_ne_self (m : ℕ) (x : Fin (m + 2)) : finRotate (m + 2) x ≠ x := by
  intro h
  have hv := congrArg Fin.val h
  rw [finRotate_val] at hv
  split_ifs at hv with hx
  · subst hx
    simp at hv
  · omega

private lemma charmatrix_finRotate_apply {K : Type*} [CommRing K] (m : ℕ) (i j : Fin (m + 2)) :
    charmatrix ((finRotate (m + 2)).permMatrix K) i j =
      (if i = j then X else 0) - (if finRotate (m + 2) i = j then 1 else 0) := by
  rw [charmatrix_apply]
  simp only [PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Option.mem_def, Option.some.injEq,
    diagonal_apply]
  split_ifs <;> simp

private theorem charpoly_permMatrix_finRotate {K : Type*} [CommRing K] (m : ℕ) :
    ((finRotate (m + 2)).permMatrix K).charpoly = (X ^ (m + 2) - 1 : K[X]) := by
  set A := charmatrix ((finRotate (m + 2)).permMatrix K) with hA
  have hent : ∀ i j, A i j =
      (if i = j then X else 0) - (if finRotate (m + 2) i = j then 1 else 0) :=
    charmatrix_finRotate_apply m
  have hupper : (A.submatrix Fin.succ Fin.succ).IsUpperTriangular := by
    intro i j hij
    have hij' : (j : ℕ) < i := hij
    have h1 : (i.succ : Fin (m + 2)) ≠ j.succ := by
      intro h
      have := congrArg Fin.val h
      simp at this
      omega
    have h2 : finRotate (m + 2) i.succ ≠ j.succ := by
      intro h
      have hv := congrArg Fin.val h
      rw [finRotate_val] at hv
      split_ifs at hv
      · simp at hv
      · simp at hv
        omega
    simp only [submatrix_apply, hent, h1, h2, ↓reduceIte, sub_self]
  have hlower : (A.submatrix Fin.castSucc Fin.succ).IsLowerTriangular := by
    intro i j hij
    have hij' : (i : ℕ) < j := hij
    have h1 : (i.castSucc : Fin (m + 2)) ≠ j.succ := by
      intro h
      have := congrArg Fin.val h
      simp at this
      omega
    have h2 : finRotate (m + 2) i.castSucc ≠ j.succ := by
      intro h
      have hv := congrArg Fin.val h
      rw [finRotate_val] at hv
      split_ifs at hv with hx
      · have := congrArg Fin.val hx
        simp at this
        omega
      · simp at hv
        omega
    simp only [submatrix_apply, hent, h1, h2, ↓reduceIte, sub_self]
  have hdet0 : (A.submatrix Fin.succ Fin.succ).det = X ^ (m + 1) := by
    rw [det_of_isUpperTriangular hupper]
    simp only [submatrix_apply, hent, finRotate_ne_self, ↓reduceIte, sub_zero,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hdiag : ∀ i : Fin (m + 1), A i.castSucc i.succ = -1 := by
    intro i
    have h1 : (i.castSucc : Fin (m + 2)) ≠ i.succ := by
      intro h
      have := congrArg Fin.val h
      simp at this
    have h2 : finRotate (m + 2) i.castSucc = i.succ := by
      apply Fin.ext
      rw [finRotate_val]
      split_ifs with hx
      · have := congrArg Fin.val hx
        simp at this
        omega
      · simp
    simp only [hent, h1, h2, ↓reduceIte, zero_sub]
  have hdetL : (A.submatrix Fin.castSucc Fin.succ).det = (-1) ^ (m + 1) := by
    rw [det_of_isLowerTriangular _ hlower]
    simp [submatrix_apply, hdiag]
  have hzero : ∀ x : Fin (m + 2), x ≠ 0 ∧ x ≠ Fin.last (m + 1) → A x 0 = 0 := by
    rintro x ⟨hx0, hxl⟩
    have h2 : finRotate (m + 2) x ≠ 0 := by
      intro h
      have hv := congrArg Fin.val h
      rw [finRotate_val] at hv
      simp [hxl] at hv
    simp only [hent, hx0, h2, ↓reduceIte, sub_self]
  have hA00 : A 0 0 = X := by
    simp only [hent, finRotate_ne_self, ↓reduceIte, sub_zero]
  have hAl0 : A (Fin.last (m + 1)) 0 = -1 := by
    have h1 : (Fin.last (m + 1) : Fin (m + 2)) ≠ 0 := by
      intro h
      have := congrArg Fin.val h
      simp at this
    have h2 : finRotate (m + 2) (Fin.last (m + 1)) = 0 := finRotate_last
    simp only [hent, h1, h2, ↓reduceIte, zero_sub]
  rw [Matrix.charpoly, ← hA, det_succ_column_zero,
    Fintype.sum_eq_add 0 (Fin.last (m + 1)) (by
      intro h
      have := congrArg Fin.val h
      simp at this) (by
      intro x hx
      rw [hzero x hx]
      simp)]
  rw [Fin.succAbove_zero, Fin.succAbove_last, hdet0, hdetL, hA00, hAl0]
  have hsq : ((-1 : K[X]) ^ (m + 1)) * (-1) ^ (m + 1) = 1 := by
    rw [← mul_pow]
    simp
  simp only [Fin.val_zero, Fin.val_last, pow_zero, one_mul]
  linear_combination (-1 : K[X]) * hsq

open Equiv Equiv.Perm

private lemma permMatrix_apply' {K α : Type*} [CommRing K] [DecidableEq α] (σ : Perm α)
    (i j : α) : σ.permMatrix K i j = if σ i = j then 1 else 0 := by
  simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply]

private lemma charpoly_split {K : Type*} [CommRing K] {α : Type*} [Fintype α] [DecidableEq α]
    (σ : Perm α) (p : α → Prop) [DecidablePred p] (h : ∀ x, p (σ x) ↔ p x) :
    (σ.permMatrix K).charpoly =
      ((σ.subtypePerm h).permMatrix K).charpoly *
      ((σ.subtypePerm (p := fun x => ¬ p x) (fun x => not_congr (h x))).permMatrix K).charpoly := by
  have hblk : reindex (Equiv.sumCompl p).symm (Equiv.sumCompl p).symm (σ.permMatrix K) =
      fromBlocks ((σ.subtypePerm h).permMatrix K) 0 0
        ((σ.subtypePerm (p := fun x => ¬ p x) (fun x => not_congr (h x))).permMatrix K) := by
    ext (i | i) (j | j)
    · simp [Subtype.ext_iff]
    · simp only [reindex_apply, submatrix_apply, Equiv.symm_symm, Equiv.sumCompl_apply_inl,
        Equiv.sumCompl_apply_inr, fromBlocks_apply₁₂, Matrix.zero_apply, permMatrix_apply']
      exact ite_eq_right_iff.2 fun hh => absurd (hh ▸ (h i).2 i.2) j.2
    · simp only [reindex_apply, submatrix_apply, Equiv.symm_symm, Equiv.sumCompl_apply_inl,
        Equiv.sumCompl_apply_inr, fromBlocks_apply₂₁, Matrix.zero_apply, permMatrix_apply']
      exact ite_eq_right_iff.2 fun hh => absurd j.2 (hh ▸ fun hp => i.2 ((h i).1 hp))
    · simp [Subtype.ext_iff]
  rw [← charpoly_reindex (Equiv.sumCompl p).symm, hblk, charpoly_fromBlocks_zero₁₂]

private lemma parts_split {α : Type*} [Fintype α] [DecidableEq α]
    (σ : Perm α) (p : α → Prop) [DecidablePred p] (h : ∀ x, p (σ x) ↔ p x) :
    σ.partition.parts = (σ.subtypePerm h).partition.parts +
      (σ.subtypePerm (p := fun x => ¬ p x) (fun x => not_congr (h x))).partition.parts := by
  have hσ : σ = ofSubtype (σ.subtypePerm h) *
      ofSubtype (σ.subtypePerm (p := fun x => ¬ p x) (fun x => not_congr (h x))) := by
    ext x
    by_cases hx : p x
    · rw [Perm.mul_apply, ofSubtype_apply_of_not_mem (p := fun x => ¬ p x) _ (not_not.2 hx),
        ofSubtype_apply_of_mem _ hx, subtypePerm_apply]
    · rw [Perm.mul_apply, ofSubtype_apply_of_mem (p := fun x => ¬ p x) _ hx,
        subtypePerm_apply, ofSubtype_apply_of_not_mem _ (fun hp => hx ((h x).1 hp))]
  have hd : Disjoint (ofSubtype (σ.subtypePerm h))
      (ofSubtype (σ.subtypePerm (p := fun x => ¬ p x) (fun x => not_congr (h x)))) := by
    intro x
    by_cases hx : p x
    · exact Or.inr (ofSubtype_apply_of_not_mem (p := fun x => ¬ p x) _ (not_not.2 hx))
    · exact Or.inl (ofSubtype_apply_of_not_mem _ hx)
  have hct : σ.cycleType = (σ.subtypePerm h).cycleType +
      (σ.subtypePerm (p := fun x => ¬ p x) (fun x => not_congr (h x))).cycleType := by
    conv_lhs => rw [hσ]
    rw [hd.cycleType_mul, cycleType_ofSubtype, cycleType_ofSubtype]
  have hsupp : σ.support.card = (σ.subtypePerm h).support.card +
      (σ.subtypePerm (p := fun x => ¬ p x) (fun x => not_congr (h x))).support.card := by
    conv_lhs => rw [hσ]
    rw [hd.card_support_mul, support_ofSubtype, support_ofSubtype, Finset.card_map,
      Finset.card_map]
  have hcard : Fintype.card α = Fintype.card {x // p x} + Fintype.card {x // ¬ p x} := by
    rw [← Fintype.card_sum, Fintype.card_congr (Equiv.sumCompl p)]
  have h1 := Finset.card_le_univ (σ.subtypePerm h).support
  have h2 := Finset.card_le_univ
    (σ.subtypePerm (p := fun x => ¬ p x) (fun x => not_congr (h x))).support
  rw [parts_partition, parts_partition, parts_partition, hct, hsupp, hcard,
    show ∀ a b c d : ℕ, b ≤ a → d ≤ c → a + c - (b + d) = (a - b) + (c - d) from
      fun a b c d hb hd => by omega, Multiset.replicate_add, add_add_add_comm]
  · exact h1
  · exact h2

private lemma permMatrix_permCongr {K α β : Type*} [CommRing K] [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) (σ : Perm α) :
    (e.permCongr σ).permMatrix K = reindex e e (σ.permMatrix K) := by
  ext i j
  simp [Equiv.permCongr_apply, ← Equiv.eq_symm_apply]

private lemma cycleType_permCongr {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    [DecidableEq β] (e : α ≃ β) (σ : Perm α) : (e.permCongr σ).cycleType = σ.cycleType := by
  let f : α ≃ {b : β // True} := e.trans (Equiv.subtypeUnivEquiv fun _ => trivial).symm
  have hf : σ.extendDomain f = e.permCongr σ := by
    ext b
    rw [Perm.extendDomain_apply_subtype σ f (trivial : True)]
    simp [f, Equiv.permCongr_apply]
  rw [← hf, cycleType_extendDomain]

private lemma charpoly_permMatrix_conj {K α : Type*} [CommRing K] [Fintype α] [DecidableEq α]
    (c σ : Perm α) : ((c * σ * c⁻¹).permMatrix K).charpoly = (σ.permMatrix K).charpoly := by
  rw [permMatrix_mul, permMatrix_mul, charpoly_mul_comm, mul_assoc, ← permMatrix_mul,
    inv_mul_cancel, permMatrix_one, mul_one]

private theorem charpoly_aux {K : Type*} [CommRing K] (n : ℕ) :
    ∀ {α : Type u} [Fintype α] [DecidableEq α] (σ : Perm α), Fintype.card α ≤ n →
      (σ.permMatrix K).charpoly =
        (σ.partition.parts.map fun ℓ => (X ^ ℓ - 1 : K[X])).prod := by
  induction n with
  | zero =>
    intro α _ _ σ hn
    have : IsEmpty α := Fintype.card_eq_zero_iff.1 (by omega)
    rw [charpoly_isEmpty, Subsingleton.elim σ 1, parts_partition, cycleType_one,
      Fintype.card_eq_zero]
    simp
  | succ n ih =>
    intro α _ _ σ hn
    rcases isEmpty_or_nonempty α with hα | ⟨⟨x⟩⟩
    · rw [charpoly_isEmpty, Subsingleton.elim σ 1, parts_partition, cycleType_one,
        Fintype.card_eq_zero]
      simp
    by_cases hall : ∀ y, σ.SameCycle x y
    · by_cases hx : σ x = x
      · have h1 : σ = 1 := by
          ext y
          have hxy := (hall y).eq_of_left hx
          subst hxy
          rw [Perm.one_apply]
          exact hx
        subst h1
        rw [permMatrix_one, charpoly_one, parts_partition, cycleType_one, support_one,
          Finset.card_empty, Nat.sub_zero, zero_add, Multiset.map_replicate,
          Multiset.prod_replicate, pow_one]
      · have hcyc : σ.IsCycle := ⟨x, hx, fun y _ => hall y⟩
        have hsupp : σ.support = Finset.univ := by
          ext y
          simp only [Finset.mem_univ, iff_true, mem_support]
          intro hy
          exact hx (by rw [(hall y).eq_of_right hy]; exact hy)
        have hct : σ.cycleType = {Fintype.card α} := by
          rw [hcyc.cycleType, hsupp, Finset.card_univ]
        have h2 : 2 ≤ Fintype.card α := by
          have := hcyc.two_le_card_support
          rwa [hsupp, Finset.card_univ] at this
        obtain ⟨m, hm⟩ : ∃ m, Fintype.card α = m + 2 := ⟨Fintype.card α - 2, by omega⟩
        rw [parts_partition, hct, hsupp, Finset.card_univ, Nat.sub_self, Multiset.replicate_zero,
          add_zero, Multiset.map_singleton, Multiset.prod_singleton, hm]
        let e : α ≃ Fin (m + 2) := Fintype.equivFinOfCardEq hm
        rw [← charpoly_reindex e (σ.permMatrix K), ← permMatrix_permCongr]
        have hct' : (e.permCongr σ).cycleType = (finRotate (m + 2)).cycleType := by
          rw [cycleType_permCongr, hct, hm, cycleType_finRotate]
        obtain ⟨c, hc⟩ := isConj_iff.1 (isConj_iff_cycleType_eq.2 hct')
        rw [← charpoly_permMatrix_conj c, hc, charpoly_permMatrix_finRotate]
    · push Not at hall
      obtain ⟨y, hy⟩ := hall
      have h : ∀ z, σ.SameCycle x (σ z) ↔ σ.SameCycle x z := fun z => sameCycle_apply_right
      have hc1 : Fintype.card {z // σ.SameCycle x z} ≤ n := by
        have := Fintype.card_subtype_lt (p := fun z => σ.SameCycle x z) hy
        omega
      have hc2 : Fintype.card {z // ¬ σ.SameCycle x z} ≤ n := by
        have := Fintype.card_subtype_lt (p := fun z => ¬ σ.SameCycle x z) (x := x)
          (not_not.2 (SameCycle.refl σ x))
        omega
      rw [charpoly_split σ _ h, parts_split σ _ h, Multiset.map_add, Multiset.prod_add,
        ih _ hc1, ih _ hc2]

/-- The characteristic polynomial of a permutation matrix is `∏ (X^ℓ - 1)` over the cycles
of the permutation, fixed points included (`ℓ` runs over `σ.partition.parts`). -/
theorem charpoly_permMatrix_eq_prod {K : Type*} [CommRing K] {α : Type*} [Fintype α]
    [DecidableEq α] (σ : Equiv.Perm α) :
    (Equiv.Perm.permMatrix K σ).charpoly =
      (σ.partition.parts.map fun ℓ => (X ^ ℓ - 1 : K[X])).prod :=
  charpoly_aux (Fintype.card α) σ le_rfl

end PermCharpoly

section KroneckerPower

open Polynomial
open scoped Kronecker

/-- The permutation matrix of `(r, j) ↦ (τ r, j)` is the Kronecker product `P_τ ⊗ₖ 1`. -/
private theorem permMatrix_prodCongrLeft_eq_kronecker {K : Type*} [CommRing K] {d m : ℕ}
    (τ : Equiv.Perm (Fin d)) :
    Equiv.Perm.permMatrix K (Equiv.prodCongrLeft fun _ : Fin m => τ) =
      Equiv.Perm.permMatrix K τ ⊗ₖ (1 : Matrix (Fin m) (Fin m) K) := by
  ext ⟨a, b⟩ ⟨c, e⟩
  simp only [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
    Option.mem_def, Option.some.injEq, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Equiv.prodCongrLeft_apply, Prod.ext_iff]
  split_ifs <;> simp_all

/-- `charmatrix (A ⊗ₖ 1) = charmatrix A ⊗ₖ 1`. -/
private theorem charmatrix_kronecker_one {K : Type*} [CommRing K] {d m : ℕ}
    (A : Matrix (Fin d) (Fin d) K) :
    Matrix.charmatrix (A ⊗ₖ (1 : Matrix (Fin m) (Fin m) K)) =
      Matrix.charmatrix A ⊗ₖ (1 : Matrix (Fin m) (Fin m) K[X]) := by
  ext ⟨a, b⟩ ⟨c, e⟩
  simp only [Matrix.charmatrix_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Matrix.diagonal_apply, Prod.ext_iff]
  split_ifs <;> simp_all

/-- `τ ∈ S_d` acting on `(K^m)^d` by permuting the `d` summands (the permutation
`(r, j) ↦ (τ r, j)` of `Fin d × Fin m`) has characteristic polynomial `charpoly(P_τ)^m`. -/
theorem charpoly_permMatrix_prodCongrLeft {K : Type*} [CommRing K] {d m : ℕ}
    (τ : Equiv.Perm (Fin d)) :
    (Equiv.Perm.permMatrix K (Equiv.prodCongrLeft fun _ : Fin m => τ)).charpoly =
      (Equiv.Perm.permMatrix K τ).charpoly ^ m := by
  rw [permMatrix_prodCongrLeft_eq_kronecker, Matrix.charpoly, charmatrix_kronecker_one,
    Matrix.det_kronecker, Matrix.det_one, one_pow, mul_one, Fintype.card_fin, Matrix.charpoly]

end KroneckerPower

section RootsOfUnity

open Polynomial

private lemma roots_X_pow_sub_one_complex (ℓ : ℕ) (hℓ : 0 < ℓ) :
    (X ^ ℓ - 1 : ℂ[X]).roots =
      (Multiset.range ℓ).map fun r : ℕ => Complex.exp (2 * Real.pi * Complex.I * r / ℓ) := by
  have hζ := Complex.isPrimitiveRoot_exp ℓ hℓ.ne'
  have h1 : (X ^ ℓ - 1 : ℂ[X]) = X ^ ℓ - C 1 := by simp
  rw [h1]
  change nthRoots ℓ (1 : ℂ) = _
  rw [hζ.nthRoots_eq (one_pow ℓ)]
  refine Multiset.map_congr rfl fun r _ => ?_
  rw [mul_one, ← Complex.exp_nat_mul]
  congr 1
  ring

private lemma X_pow_sub_one_pow_ne_zero (ℓ : ℕ) (hℓ : 0 < ℓ) (m : ℕ) :
    (X ^ ℓ - 1 : ℂ[X]) ^ m ≠ 0 := by
  refine pow_ne_zero m ?_
  have h1 : (X ^ ℓ - 1 : ℂ[X]) = X ^ ℓ - C 1 := by simp
  rw [h1]
  exact X_pow_sub_C_ne_zero hℓ 1

/-- The complex roots of `∏_{ℓ ∈ s} (X^ℓ - 1)^m` are, for each `ℓ`, the `ℓ`-th roots of unity
`exp(2πi r/ℓ)` (`0 ≤ r < ℓ`), each repeated `m` times. -/
theorem roots_prod_X_pow_sub_one_pow (s : Multiset ℕ) (hs : ∀ ℓ ∈ s, 0 < ℓ) (m : ℕ) :
    ((s.map fun ℓ => (X ^ ℓ - 1 : ℂ[X]) ^ m).prod).roots =
      (s.map fun ℓ => m • (Multiset.range ℓ).map fun r : ℕ =>
        Complex.exp (2 * Real.pi * Complex.I * r / ℓ)).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    have ha : 0 < a := hs a (Multiset.mem_cons_self a t)
    have ht : ∀ ℓ ∈ t, 0 < ℓ := fun ℓ hℓ => hs ℓ (Multiset.mem_cons_of_mem hℓ)
    have hprod : (t.map fun ℓ => (X ^ ℓ - 1 : ℂ[X]) ^ m).prod ≠ 0 := by
      refine Multiset.prod_ne_zero fun h0 => ?_
      obtain ⟨ℓ, hℓ, hℓ0⟩ := Multiset.mem_map.mp h0
      exact X_pow_sub_one_pow_ne_zero ℓ (ht ℓ hℓ) m hℓ0
    rw [Multiset.map_cons, Multiset.prod_cons,
      roots_mul (mul_ne_zero (X_pow_sub_one_pow_ne_zero a ha m) hprod), ih ht,
      Multiset.map_cons, Multiset.sum_cons, roots_pow, roots_X_pow_sub_one_complex a ha]

end RootsOfUnity

section Age

/-- The normalized eigenvalue angles of `τ` on `(ℂ^m)^d`: for each cycle length `ℓ` of `τ`
(fixed points included), the angles `r/ℓ` (`0 ≤ r < ℓ`), each `m` times. -/
def reidTaiAngles {d : ℕ} (τ : Equiv.Perm (Fin d)) (m : ℕ) : Multiset ℚ :=
  (τ.partition.parts.map fun ℓ => m • (Multiset.range ℓ).map fun r : ℕ => (r : ℚ) / ℓ).sum

/-- Every normalized angle lies in `[0, 1)`. -/
theorem reidTaiAngles_mem {d : ℕ} (τ : Equiv.Perm (Fin d)) (m : ℕ) :
    ∀ θ ∈ reidTaiAngles τ m, 0 ≤ θ ∧ θ < 1 := by
  intro θ hθ
  unfold reidTaiAngles at hθ
  obtain ⟨S, hS, hθS⟩ := Multiset.mem_join.1 hθ
  obtain ⟨ℓ, hℓ, rfl⟩ := Multiset.mem_map.1 hS
  obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.1 (Multiset.mem_of_mem_nsmul hθS)
  have hℓpos : (0 : ℚ) < ℓ := by exact_mod_cast τ.partition.parts_pos hℓ
  have hrℓ : (r : ℚ) < ℓ := by exact_mod_cast Multiset.mem_range.1 hr
  exact ⟨div_nonneg (Nat.cast_nonneg r) hℓpos.le, (div_lt_one hℓpos).2 hrℓ⟩

/-- `∑_{r < ℓ} r/ℓ = (ℓ - 1)/2` for `ℓ ≥ 1`. -/
theorem sum_range_div_self {ℓ : ℕ} (hℓ : 0 < ℓ) :
    ∑ r ∈ Finset.range ℓ, (r : ℚ) / ℓ = ((ℓ : ℚ) - 1) / 2 := by
  have hgauss := Finset.sum_range_id_mul_two ℓ
  have hq : (∑ r ∈ Finset.range ℓ, (r : ℚ)) * 2 = (ℓ : ℚ) * ((ℓ : ℚ) - 1) := by
    have h' : ((∑ i ∈ Finset.range ℓ, i : ℕ) : ℚ) * 2 = ((ℓ * (ℓ - 1) : ℕ) : ℚ) := by
      exact_mod_cast hgauss
    rw [Nat.cast_sum, Nat.cast_mul, Nat.cast_sub hℓ, Nat.cast_one] at h'
    exact h'
  have hℓq : (ℓ : ℚ) ≠ 0 := by exact_mod_cast hℓ.ne'
  rw [← Finset.sum_div]
  field_simp
  linarith [hq]

/-- Image of a sum of multisets. -/
theorem map_sum_map {α β γ : Type*} (s : Multiset α) (F : α → Multiset β) (f : β → γ) :
    ((s.map F).sum).map f = (s.map fun a => (F a).map f).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp [Multiset.map_add, ih]

/-- **Lemma 6.1(2), eigenvalues.** The eigenvalues of `τ` on `(ℂ^m)^d` (roots of the
characteristic polynomial, with multiplicity) are exactly `e^{2πiθ}`, `θ ∈ reidTaiAngles τ m`. -/
theorem reidTai_eigenvalues {d : ℕ} (τ : Equiv.Perm (Fin d)) (m : ℕ) :
    (Equiv.Perm.permMatrix ℂ (Equiv.prodCongrLeft fun _ : Fin m => τ)).charpoly.roots =
      (reidTaiAngles τ m).map fun θ : ℚ => Complex.exp (2 * Real.pi * Complex.I * θ) := by
  rw [charpoly_permMatrix_prodCongrLeft, charpoly_permMatrix_eq_prod, ← Multiset.prod_map_pow,
    roots_prod_X_pow_sub_one_pow _ (fun ℓ h => τ.partition.parts_pos h) m, reidTaiAngles,
    map_sum_map]
  refine congrArg Multiset.sum (Multiset.map_congr rfl fun ℓ _ => ?_)
  rw [Multiset.map_nsmul, Multiset.map_map]
  congr 2
  funext r
  simp only [Function.comp_apply]
  push_cast
  ring_nf

/-- Sum of the angles over a multiset of cycle lengths. -/
theorem sum_angles (m : ℕ) (s : Multiset ℕ) (hs : ∀ ℓ ∈ s, 0 < ℓ) :
    ((s.map fun ℓ => m • (Multiset.range ℓ).map fun r : ℕ => (r : ℚ) / ℓ).sum).sum =
      (m : ℚ) * ((s.sum : ℚ) - Multiset.card s) / 2 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have ha : 0 < a := hs a (Multiset.mem_cons.2 (Or.inl rfl))
    have hrest : ∀ ℓ ∈ s, 0 < ℓ := fun ℓ h => hs ℓ (Multiset.mem_cons.2 (Or.inr h))
    rw [Multiset.map_cons, Multiset.sum_cons, Multiset.sum_add, ih hrest, Multiset.sum_nsmul]
    have hsum : ((Multiset.range a).map fun r : ℕ => (r : ℚ) / a).sum = ((a : ℚ) - 1) / 2 :=
      sum_range_div_self ha
    rw [hsum, Multiset.sum_cons, Multiset.card_cons, nsmul_eq_mul]
    push_cast
    ring

/-- **Lemma 6.1(2), the exact Reid–Tai age.** `age(τ) = ∑ θ = m (d - c) / 2`, where `c` is the
number of cycles of `τ` (fixed points included). -/
theorem reidTai_age {d : ℕ} (τ : Equiv.Perm (Fin d)) (m : ℕ) :
    (reidTaiAngles τ m).sum = (m : ℚ) * ((d : ℚ) - Multiset.card τ.partition.parts) / 2 := by
  rw [reidTaiAngles, sum_angles m _ (fun ℓ h => τ.partition.parts_pos h), τ.partition.parts_sum]
  have hd : ((Fintype.card (Fin d) : ℕ) : ℚ) = d := by rw [Fintype.card_fin]
  rw [hd]

/-- **Lemma 6.1(2), bounds.** For `τ ≠ 1`: `age(τ) ≥ m/2`; hence `≥ 1` when `m ≥ 2`, and `> 1`
when `m ≥ 3`. -/
theorem reidTai_age_ge {d : ℕ} {τ : Equiv.Perm (Fin d)} (hτ : τ ≠ 1) (m : ℕ) :
    (m : ℚ) / 2 ≤ (reidTaiAngles τ m).sum ∧ (2 ≤ m → 1 ≤ (reidTaiAngles τ m).sum) ∧
      (3 ≤ m → 1 < (reidTaiAngles τ m).sum) := by
  have hc : Multiset.card τ.partition.parts + 1 ≤ d := parts_card_lt_of_ne_one hτ
  have hcq : (Multiset.card τ.partition.parts : ℚ) + 1 ≤ d := by exact_mod_cast hc
  have hm : (0 : ℚ) ≤ m := Nat.cast_nonneg m
  have hbase : (m : ℚ) / 2 ≤ (reidTaiAngles τ m).sum := by
    rw [reidTai_age]
    have : (m : ℚ) * 1 ≤ (m : ℚ) * ((d : ℚ) - Multiset.card τ.partition.parts) :=
      mul_le_mul_of_nonneg_left (by linarith) hm
    linarith
  refine ⟨hbase, fun h2 => ?_, fun h3 => ?_⟩
  · have : (2 : ℚ) ≤ m := by exact_mod_cast h2
    linarith
  · have : (3 : ℚ) ≤ m := by exact_mod_cast h3
    linarith

end Age

end IsolatedPoints085

end
