/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/

module

public import Mathlib.Algebra.Order.BigOperators.Ring.Multiset
public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.LinearAlgebra.Charpoly.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Charpoly
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# Spectral floor for integral, positive, bounded spectra

This file formalizes the eigenvalue floor inside the proof of the paper's
Poincaré–Rosati Eigenvalue Descent (Lemma 4.4).
There, `Ψ₀ = Ψ|_{B^⊥}` is represented on `H₁(B^⊥(ℂ), ℤ) ≅ ℤ^{2 dim B^⊥}` by an integer matrix
whose characteristic polynomial has strictly positive real roots `λⱼ ≤ s d₁`; the paper
concludes `λ_min ≥ (s d₁)^{-(2 dim B^⊥ - 1)}` and then
`(s d₁)^{-(2g-1)} ĥ(P_inv) ≤ ⟨P_inv, Ψ P_inv⟩`.

* `multiset_floor_of_prod_ge_one` — the scalar engine: positive reals `≤ c` with product `≥ 1`
  are each `≥ 1 / c ^ (card - 1)`.
* `spectral_floor_int_poly` — a monic integer polynomial of degree `n` with `n` real
  roots (with multiplicity), all in `(0, c]`, has every root `≥ 1 / c ^ (n - 1)`.
* `spectral_floor_int_matrix` — (the paper's wording) the same for the characteristic
  polynomial of an `n × n` integer matrix.
* `rayleigh_ge_of_eigenvalues_ge` — a self-adjoint operator whose eigenvalues are `≥ m`
  satisfies `m ‖x‖² ≤ ⟪x, T x⟫`.
* `spectral_floor_selfAdjoint_of_isRoot` — (general form) if every eigenvalue of a
  self-adjoint `T` is a root of such an integer polynomial `q`, then
  `‖x‖² / c ^ (deg q - 1) ≤ ⟪x, T x⟫`.  The space need not be the lattice space: in the paper
  one may take any finite-dimensional `Ψ`-stable subspace containing `P_inv`.
* `spectral_floor_selfAdjoint` — (charpoly form) if `T` itself has integral
  characteristic polynomial and eigenvalues in `(0, c]`, then
  `‖x‖² / c ^ (dim V - 1) ≤ ⟪x, T x⟫`.
-/

@[expose] public section

open Polynomial

namespace IsolatedPoints085

/-- A multiset of reals in `[0, c]` has product at most `c ^ card`. -/
theorem multiset_prod_le_pow_card {c : ℝ} (t : Multiset ℝ) (ht : ∀ y ∈ t, 0 ≤ y ∧ y ≤ c) :
    t.prod ≤ c ^ Multiset.card t := by
  induction t using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    have ha := ht a (Multiset.mem_cons.2 (Or.inl rfl))
    have ht' : ∀ y ∈ t, 0 ≤ y ∧ y ≤ c := fun y hy => ht y (Multiset.mem_cons.2 (Or.inr hy))
    rw [Multiset.prod_cons, Multiset.card_cons, pow_succ']
    exact mul_le_mul ha.2 (ih ht') (Multiset.prod_nonneg fun y hy => (ht' y hy).1)
      (le_trans ha.1 ha.2)

/-- Scalar engine of the spectral floor: if every element of a multiset `s` of reals lies in
`(0, c]` and `1 ≤ ∏ s`, then every element is at least `1 / c ^ (card s - 1)`. -/
theorem multiset_floor_of_prod_ge_one (s : Multiset ℝ) {c : ℝ}
    (hs : ∀ x ∈ s, 0 < x ∧ x ≤ c) (hprod : 1 ≤ s.prod) :
    ∀ x ∈ s, 1 / c ^ (Multiset.card s - 1) ≤ x := by
  intro x hx
  have hxpos : 0 < x := (hs x hx).1
  have hc : 0 < c := lt_of_lt_of_le hxpos (hs x hx).2
  obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem hx
  have ht : t.prod ≤ c ^ Multiset.card t :=
    multiset_prod_le_pow_card t fun y hy =>
      ⟨(hs y (Multiset.mem_cons.2 (Or.inr hy))).1.le, (hs y (Multiset.mem_cons.2 (Or.inr hy))).2⟩
  rw [Multiset.prod_cons] at hprod
  rw [Multiset.card_cons, Nat.add_sub_cancel, div_le_iff₀ (pow_pos hc _)]
  calc (1 : ℝ) ≤ x * t.prod := hprod
    _ ≤ x * c ^ Multiset.card t := mul_le_mul_of_nonneg_left ht hxpos.le

/-- **Lemma 4.4, spectral floor for integer polynomials.** Let `p ∈ ℤ[X]` be monic of degree `n`
whose image in `ℝ[X]` has `n` real roots counted with multiplicity, all in `(0, c]`.
Then every root is at least `1 / c ^ (n - 1)`.
(Paper: `λ_min ≥ (s d₁)^{-(2 dim B^⊥ - 1)}`, with `c = s d₁`, `n = 2 dim B^⊥`.) -/
theorem spectral_floor_int_poly (p : ℤ[X]) (hp : p.Monic)
    (hsplit : Multiset.card (p.map (Int.castRingHom ℝ)).roots = p.natDegree) {c : ℝ}
    (hroots : ∀ x ∈ (p.map (Int.castRingHom ℝ)).roots, 0 < x ∧ x ≤ c) :
    ∀ x ∈ (p.map (Int.castRingHom ℝ)).roots, 1 / c ^ (p.natDegree - 1) ≤ x := by
  have hinj : Function.Injective (Int.castRingHom ℝ) := Int.cast_injective
  have hqdeg : (p.map (Int.castRingHom ℝ)).natDegree = p.natDegree :=
    natDegree_map_eq_of_injective hinj p
  have hqmon : (p.map (Int.castRingHom ℝ)).Monic := hp.map _
  have hqs : Splits (p.map (Int.castRingHom ℝ)) :=
    splits_iff_card_roots.mpr (by rw [hsplit, hqdeg])
  have hcoeff := hqs.coeff_zero_eq_prod_roots_of_monic hqmon
  rw [coeff_map, hqdeg] at hcoeff
  have hpos : 0 < (p.map (Int.castRingHom ℝ)).roots.prod :=
    Multiset.prod_pos fun x hx => (hroots x hx).1
  have habs : |((p.coeff 0 : ℤ) : ℝ)| = (p.map (Int.castRingHom ℝ)).roots.prod := by
    have h0 : (Int.castRingHom ℝ) (p.coeff 0) = ((p.coeff 0 : ℤ) : ℝ) := rfl
    rw [← h0, hcoeff, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_pos hpos]
  have hne : p.coeff 0 ≠ 0 := by
    intro h0
    rw [h0, Int.cast_zero, abs_zero] at habs
    linarith
  have hone : (1 : ℝ) ≤ (p.map (Int.castRingHom ℝ)).roots.prod := by
    rw [← habs, ← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hne
  have hfloor := multiset_floor_of_prod_ge_one _ hroots hone
  rwa [hsplit] at hfloor

/-- **Lemma 4.4, spectral floor (integer-matrix form)** — the paper's wording. If the characteristic polynomial of an
`n × n` integer matrix `A` has `n` real roots counted with multiplicity, all in `(0, c]`, then
every root is at least `1 / c ^ (n - 1)`. -/
theorem spectral_floor_int_matrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (hsplit : Multiset.card (A.map (Int.castRingHom ℝ)).charpoly.roots = n) {c : ℝ}
    (hroots : ∀ x ∈ (A.map (Int.castRingHom ℝ)).charpoly.roots, 0 < x ∧ x ≤ c) :
    ∀ x ∈ (A.map (Int.castRingHom ℝ)).charpoly.roots, 1 / c ^ (n - 1) ≤ x := by
  have hdeg : A.charpoly.natDegree = n := by simp
  rw [Matrix.charpoly_map] at hsplit hroots ⊢
  have hfloor := spectral_floor_int_poly A.charpoly A.charpoly_monic (by rw [hsplit, hdeg]) hroots
  rwa [hdeg] at hfloor

section InnerProduct

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Rayleigh lower bound: a self-adjoint operator all of whose eigenvalues (as listed by the
spectral theorem) are at least `m` satisfies `m ‖x‖² ≤ ⟪x, T x⟫`. -/
theorem rayleigh_ge_of_eigenvalues_ge (T : V →ₗ[ℝ] V) (hT : T.IsSymmetric) {n : ℕ}
    (hn : Module.finrank ℝ V = n) {m : ℝ} (hm : ∀ i, m ≤ hT.eigenvalues hn i) (x : V) :
    m * ‖x‖ ^ 2 ≤ inner ℝ x (T x) := by
  have happly : ∀ i, T (hT.eigenvectorBasis hn i) =
      hT.eigenvalues hn i • hT.eigenvectorBasis hn i := fun i => by
    simpa only [RCLike.ofReal_real_eq_id, id] using hT.apply_eigenvectorBasis hn i
  have hexp : inner ℝ x (T x) =
      ∑ i, hT.eigenvalues hn i * (inner ℝ (hT.eigenvectorBasis hn i) x) ^ 2 := by
    rw [← (hT.eigenvectorBasis hn).sum_inner_mul_inner x (T x)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hT (hT.eigenvectorBasis hn i) x, happly i, real_inner_smul_left,
      real_inner_comm (hT.eigenvectorBasis hn i) x]
    ring
  have hnorm : ‖x‖ ^ 2 = ∑ i, (inner ℝ (hT.eigenvectorBasis hn i) x) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← (hT.eigenvectorBasis hn).sum_inner_mul_inner x x]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [real_inner_comm (hT.eigenvectorBasis hn i) x]
    ring
  rw [hexp, hnorm, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hm i) (sq_nonneg _)

/-- **Lemma 4.4, spectral floor for self-adjoint operators (general form).** Let `q ∈ ℤ[X]` be monic,
with `deg q` real roots counted with multiplicity, all in `(0, c]`. If every eigenvalue of the
self-adjoint operator `T` is a root of `q`, then `‖x‖² / c ^ (deg q - 1) ≤ ⟪x, T x⟫`.
(Paper: `(s d₁)^{-(2g-1)} ĥ(P_inv) ≤ ⟨P_inv, Ψ(P_inv)⟩`; the eigenvalues of `Ψ` on any
finite-dimensional `Ψ`-stable subspace are roots of the integral characteristic polynomial
of `Ψ₀` on `H₁(B^⊥, ℤ)`.) -/
theorem spectral_floor_selfAdjoint_of_isRoot (T : V →ₗ[ℝ] V) (hT : T.IsSymmetric)
    (q : ℤ[X]) (hq : q.Monic)
    (hsplit : Multiset.card (q.map (Int.castRingHom ℝ)).roots = q.natDegree) {c : ℝ}
    (hroots : ∀ x ∈ (q.map (Int.castRingHom ℝ)).roots, 0 < x ∧ x ≤ c)
    (hev : ∀ μ : ℝ, Module.End.HasEigenvalue T μ → (q.map (Int.castRingHom ℝ)).IsRoot μ)
    (x : V) :
    1 / c ^ (q.natDegree - 1) * ‖x‖ ^ 2 ≤ inner ℝ x (T x) := by
  have hqne : q.map (Int.castRingHom ℝ) ≠ 0 := (hq.map _).ne_zero
  refine rayleigh_ge_of_eigenvalues_ge T hT rfl (fun i => ?_) x
  refine spectral_floor_int_poly q hq hsplit hroots _ ?_
  exact (mem_roots hqne).2 (hev _ (hT.hasEigenvalue_eigenvalues rfl i))

/-- **Lemma 4.4, spectral floor (charpoly form).** If a self-adjoint operator `T` on an `n`-dimensional real inner
product space has integral characteristic polynomial and all eigenvalues in `(0, c]`, then
`‖x‖² / c ^ (n - 1) ≤ ⟪x, T x⟫` for every `x`. -/
theorem spectral_floor_selfAdjoint (T : V →ₗ[ℝ] V) (hT : T.IsSymmetric) (q : ℤ[X])
    (hq : T.charpoly = q.map (Int.castRingHom ℝ)) {c : ℝ}
    (hev : ∀ μ : ℝ, Module.End.HasEigenvalue T μ → 0 < μ ∧ μ ≤ c) (x : V) :
    1 / c ^ (Module.finrank ℝ V - 1) * ‖x‖ ^ 2 ≤ inner ℝ x (T x) := by
  have hinj : Function.Injective (Int.castRingHom ℝ) := Int.cast_injective
  have hchar : T.charpoly = ∏ i, (X - C (hT.eigenvalues rfl i)) := by
    simpa only [RCLike.ofReal_real_eq_id, id] using hT.charpoly_eq rfl
  have hprod : (∏ i, (X - C (hT.eigenvalues rfl i)) : ℝ[X]) =
      ((Finset.univ.val.map (hT.eigenvalues rfl)).map fun a => X - C a).prod := by
    rw [Multiset.map_map]
    rfl
  have hroots : (q.map (Int.castRingHom ℝ)).roots =
      Finset.univ.val.map (hT.eigenvalues (rfl : Module.finrank ℝ V = _)) := by
    rw [← hq, hchar, hprod, roots_multiset_prod_X_sub_C]
  have hdeg : q.natDegree = Module.finrank ℝ V := by
    rw [← natDegree_map_eq_of_injective hinj q, ← hq, hchar, hprod,
      natDegree_multiset_prod_X_sub_C_eq_card]
    simp
  have hqmon : q.Monic := monic_of_injective hinj (hq ▸ T.charpoly_monic)
  have hsplit : Multiset.card (q.map (Int.castRingHom ℝ)).roots = q.natDegree := by
    rw [hroots, hdeg]
    simp
  have hrootsbd : ∀ y ∈ (q.map (Int.castRingHom ℝ)).roots, 0 < y ∧ y ≤ c := by
    intro y hy
    rw [hroots, Multiset.mem_map] at hy
    obtain ⟨i, _, rfl⟩ := hy
    exact hev _ (hT.hasEigenvalue_eigenvalues rfl i)
  have hisroot : ∀ μ : ℝ, Module.End.HasEigenvalue T μ →
      (q.map (Int.castRingHom ℝ)).IsRoot μ := fun μ hμ => by
    rw [← hq]
    exact (Module.End.hasEigenvalue_iff_isRoot_charpoly T μ).1 hμ
  have := spectral_floor_selfAdjoint_of_isRoot T hT q hqmon hsplit hrootsbd hisroot x
  rwa [hdeg] at this

end InnerProduct

end IsolatedPoints085
