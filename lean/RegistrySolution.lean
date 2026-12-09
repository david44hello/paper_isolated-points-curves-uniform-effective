/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/

module

public import Mathlib.Algebra.CharZero.Defs
public import Mathlib.Algebra.Module.Equiv.Basic
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Data.Finsupp.Weight
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.RootsOfUnity.Complex
import IsolatedPoints085

/-!
# Comparator solution

The three statements of `RegistryChallenge.lean`, each proved directly in term mode by the
corresponding theorems of the library `IsolatedPoints085/`.
-/

@[expose] public section

namespace IsolatedPoints085Registry

open Polynomial Finset

/-- Multi-indices `γ` with `1 ≤ |γ| ≤ d`: the coordinates of the affine chart `V_0`. -/
def ChartIndex (N d : ℕ) : Type := {γ : Fin N →₀ ℕ // 1 ≤ γ.degree ∧ γ.degree ≤ d}

/-- The affine Chow coordinates `c̃_γ(y)`: the coefficient of `u^γ` in
`∏_r (1 + ∑_j y^(r)_j u_j)`. -/
noncomputable def chowCoord {K : Type*} [Field K] {N d : ℕ} (y : Fin d → Fin N → K)
    (γ : ChartIndex N d) : K :=
  (∏ r, (1 + ∑ j, MvPolynomial.C (y r j) * MvPolynomial.X j) : MvPolynomial (Fin N) K).coeff γ.1

/-- Cutout weight `≤ δ` on an arbitrary index type `ι`: `S ⊆ K^ι` is the common zero set of a
family of polynomials of total degree `≤ δ`. -/
def CutOutInWeightOn {ι K : Type*} [Field K] (δ : ℕ) (S : Set (ι → K)) : Prop :=
  ∃ T : Set (MvPolynomial ι K), (∀ A ∈ T, A.totalDegree ≤ δ) ∧
    S = {x | ∀ A ∈ T, MvPolynomial.eval x A = 0}

/-- The normalized eigenvalue angles of `τ ∈ S_d` acting on `(ℂ^m)^d`: for each cycle length `ℓ`
of `τ` (fixed points included), the angles `r / ℓ` (`0 ≤ r < ℓ`), each with multiplicity `m`. -/
def reidTaiAngles {d : ℕ} (τ : Equiv.Perm (Fin d)) (m : ℕ) : Multiset ℚ :=
  (τ.partition.parts.map fun ℓ => m • (Multiset.range ℓ).map fun r : ℕ => (r : ℚ) / ℓ).sum

theorem lem_2_2_chart_cutout_weight {K : Type*} [Field K] [IsAlgClosed K] [CharZero K]
    {N d σ : ℕ} (m : ℕ)
    (hBrill : CutOutInWeightOn (d + 1) (Set.range (chowCoord (K := K) (N := N) (d := d))))
    (G : Set (MvPolynomial (Fin (N + 1)) K)) (hG : ∀ F ∈ G, ∃ e ≤ σ, F.IsHomogeneous e) :
    CutOutInWeightOn (max (d + 1) (d * σ))
      {c | ∃ x : Fin d → Fin (N + 1) → K,
        (∀ r, ∑ j : Fin (N + 1), (m : K) ^ (j : ℕ) * x r j ≠ 0) ∧
        (∀ r, ∀ F ∈ G, MvPolynomial.eval (x r) F = 0) ∧
        chowCoord (fun r i => x r i.succ / ∑ j : Fin (N + 1), (m : K) ^ (j : ℕ) * x r j) = c} :=
  IsolatedPoints085.chart_cutout_weight_all m hBrill G hG

theorem lem_4_4_spectral_descent {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {s : ℕ} {d₁ : ℝ} (hd₁ : 0 ≤ d₁) (π : Fin s → V →ₗ[ℝ] V)
    (hπs : ∀ i, (π i).IsSymmetric) (hπi : ∀ i, (π i).comp (π i) = π i)
    (q : ℤ[X]) (hq : q.Monic)
    (hsplit : Multiset.card (q.map (Int.castRingHom ℝ)).roots = q.natDegree)
    (hroots : ∀ y ∈ (q.map (Int.castRingHom ℝ)).roots, 0 < y ∧ y ≤ (s : ℝ) * d₁)
    (hev : ∀ μ : ℝ, Module.End.HasEigenvalue (d₁ • ∑ i, π i) μ →
      (q.map (Int.castRingHom ℝ)).IsRoot μ)
    {U : ℝ} (x : V) (hx : ∀ i, ‖π i x‖ ≤ U) :
    ‖x‖ ^ 2 ≤ ((s : ℝ) * d₁) ^ q.natDegree * U ^ 2 :=
  IsolatedPoints085.spectral_descent hd₁ π hπs hπi q hq hsplit hroots hev x hx

theorem lem_6_1_reid_tai_stabilizer {d : ℕ} (τ : Equiv.Perm (Fin d)) (m : ℕ) :
    Module.finrank ℂ (LinearMap.ker (LinearMap.funLeft ℂ (Fin m → ℂ) ⇑τ - LinearMap.id)) =
      m * Multiset.card τ.partition.parts ∧
    (2 ≤ m → τ ≠ 1 →
      Module.finrank ℂ (LinearMap.ker (LinearMap.funLeft ℂ (Fin m → ℂ) ⇑τ - LinearMap.id)) + 2 ≤
          Module.finrank ℂ (Fin d → Fin m → ℂ) ∧
        Module.finrank ℂ (LinearMap.ker (LinearMap.funLeft ℂ (Fin m → ℂ) ⇑τ - LinearMap.id)) + 1 ≠
          Module.finrank ℂ (Fin d → Fin m → ℂ)) ∧
    (Equiv.Perm.permMatrix ℂ (Equiv.prodCongrLeft fun _ : Fin m => τ)).charpoly =
      ((τ.partition.parts.map fun ℓ => (X ^ ℓ - 1 : ℂ[X])).prod) ^ m ∧
    (∀ θ ∈ reidTaiAngles τ m, 0 ≤ θ ∧ θ < 1) ∧
    (Equiv.Perm.permMatrix ℂ (Equiv.prodCongrLeft fun _ : Fin m => τ)).charpoly.roots =
      (reidTaiAngles τ m).map (fun θ : ℚ => Complex.exp (2 * Real.pi * Complex.I * θ)) ∧
    (reidTaiAngles τ m).sum = (m : ℚ) * ((d : ℚ) - Multiset.card τ.partition.parts) / 2 ∧
    (τ ≠ 1 → (m : ℚ) / 2 ≤ (reidTaiAngles τ m).sum ∧
      (2 ≤ m → 1 ≤ (reidTaiAngles τ m).sum) ∧
      (3 ≤ m → 1 < (reidTaiAngles τ m).sum)) ∧
    (Equiv.Perm.permMatrix ℂ (Equiv.prodCongrLeft fun _ : Fin m => τ)).det =
      (((Equiv.Perm.sign τ ^ m : ℤˣ) : ℤ) : ℂ) ∧
    (∀ r : ℕ, (Equiv.Perm.permMatrix ℂ (Equiv.prodCongrLeft fun _ : Fin m => τ)).det ^ (2 * r) = 1) :=
  ⟨IsolatedPoints085.finrank_fixed_perm_action ℂ m τ,
   fun hm hτ => IsolatedPoints085.no_pseudoReflection_perm_action ℂ hm hτ,
   Eq.trans (IsolatedPoints085.charpoly_permMatrix_prodCongrLeft (K := ℂ) (m := m) τ)
     (congrArg (· ^ m) (IsolatedPoints085.charpoly_permMatrix_eq_prod (K := ℂ) τ)),
   IsolatedPoints085.reidTaiAngles_mem τ m,
   IsolatedPoints085.reidTai_eigenvalues τ m,
   IsolatedPoints085.reidTai_age τ m,
   fun hτ => IsolatedPoints085.reidTai_age_ge hτ m,
   IsolatedPoints085.perm_action_det (m := m) ℂ τ,
   IsolatedPoints085.perm_action_det_pow_even (m := m) ℂ τ⟩

end IsolatedPoints085Registry

end
