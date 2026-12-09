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

/-!
# Comparator challenge — three algebraic, spectral, and singularity engines of
"Rank-Free Uniform Boundedness and Explicit Effective Heights in Every Degree:
Isolated Points on Curves, Symmetric-Power Mordell–Lang, and Bombieri–Lang"

Statement side only: this file is Comparator scaffolding whose three compared theorems
below are deliberately left open. All proofs live in `IsolatedPoints085/` and
`RegistrySolution.lean`, which compile with zero open proofs and zero custom Lean axioms
on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

Among the three compared targets:
* `lem_2_2_chart_cutout_weight` — **Lemma 2.2, Part 2(b)** on every Vandermonde chart `U_m`:
  over an algebraically closed field `K` of characteristic `0`, the image of `Sym^d X` is cut out
  in total degree `≤ max(d + 1, dσ)`, taking Brill's equations for `Split_d(ℙ^N) ∩ V_0`
  (degree `≤ d + 1`) as the explicit named hypothesis `hBrill`.
* `lem_4_4_spectral_descent` — **Lemma 4.4(2)** (Poincaré–Rosati eigenvalue descent,
  unconditional): for `Ψ = d₁ ∑_{i=1}^s π_i` built from orthogonal projections `π_i` on a
  finite-dimensional real inner product space whose eigenvalues are roots of a monic integer
  polynomial `q ∈ ℤ[X]` splitting into `deg q` real roots in `(0, s d₁]`, `‖π_i x‖ ≤ U` for all
  `i` implies `‖x‖² ≤ (s d₁)^(deg q) U²`.
* `lem_6_1_reid_tai_stabilizer` — **Lemma 6.1(1)–(3)** (stabilizer fixed space, zero
  pseudo-reflections, spectrum, exact Reid–Tai age, and determinant, unconditional): for
  `τ ∈ S_d` acting on `(ℂ^m)^d` by permuting the `d` summands, the fixed space has dimension
  `m c` (codimension `≥ 2` for `m ≥ 2, τ ≠ 1`, so zero pseudo-reflections), the characteristic
  polynomial is `(∏_ℓ (X^ℓ - 1))^m`, the eigenvalues are `e^{2πiθ}` for normalized angles
  `θ ∈ [0, 1)`, the exact Reid–Tai age is `m(d - c)/2` (`≥ m/2` for `τ ≠ 1`, hence `≥ 1` for
  `m ≥ 2` and `> 1` for `m ≥ 3`), and `det = (sgn τ)^m` with all even powers equal to `1`.

The paper's arithmetic-geometric theorems on curves, Jacobians, symmetric-power Mordell–Lang,
and higher-dimensional Bombieri–Lang (Theorems 1.1–1.4, 3.1, 4.7, 5.4–5.6, 6.3–6.4;
Corollaries 3.2–3.3, 4.8) rest on external literature results (Inputs A–D) and scheme/Jacobian/
height infrastructure not yet in Mathlib; they are NOT compared here. Additional supporting
engines (Vandermonde cover, Chow injectivity and Galois rationality, Tate telescoping,
univariate Chow specialization, diagonal codimension, and Remark 6.5 Jacobian/combinatorial
checks) are proved in `IsolatedPoints085/`.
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

/-- **Lemma 2.2, Part 2(b)** (uniform cutout weight of `Sym^d X` on every Vandermonde chart
`U_m`), conditional on Brill's equations (`hBrill`). Let `K` be an algebraically closed field of
characteristic `0`, let `X ⊆ ℙ^N` be the common zero set of a family `G` of homogeneous
polynomials of degree `≤ σ`, and let `m : ℕ`. On the chart `U_m = {H(1, m, …, m^N) ≠ 0}`,
identified with `V_0` via `Sym^d(g_m)`, a cycle `x^(1), …, x^(d)` on `X` with
`ℓ_m(x^(r)) = ∑_j m^j x^(r)_j ≠ 0` has affine Chow coordinates `chowCoord y'` with
`y'^(r)_i = x^(r)_{i+1} / ℓ_m(x^(r))`. Assuming `Split_d(ℙ^N) ∩ V_0` (the range of `chowCoord`)
is cut out in total degree `≤ d + 1` (Brill's equations, `hBrill`), the image of `Sym^d X` in
`U_m` is cut out in total degree `≤ max(d + 1, dσ)`. -/
theorem lem_2_2_chart_cutout_weight {K : Type*} [Field K] [IsAlgClosed K] [CharZero K]
    {N d σ : ℕ} (m : ℕ)
    (hBrill : CutOutInWeightOn (d + 1) (Set.range (chowCoord (K := K) (N := N) (d := d))))
    (G : Set (MvPolynomial (Fin (N + 1)) K)) (hG : ∀ F ∈ G, ∃ e ≤ σ, F.IsHomogeneous e) :
    CutOutInWeightOn (max (d + 1) (d * σ))
      {c | ∃ x : Fin d → Fin (N + 1) → K,
        (∀ r, ∑ j : Fin (N + 1), (m : K) ^ (j : ℕ) * x r j ≠ 0) ∧
        (∀ r, ∀ F ∈ G, MvPolynomial.eval (x r) F = 0) ∧
        chowCoord (fun r i => x r i.succ / ∑ j : Fin (N + 1), (m : K) ^ (j : ℕ) * x r j) = c} :=
  sorry

/-- **Lemma 4.4(2)** (Poincaré–Rosati eigenvalue descent inequality, unconditional). Let
`π₁, …, π_s` be orthogonal projections (self-adjoint idempotents) on a finite-dimensional real
inner product space `V`, let `d₁ ≥ 0`, and set `Ψ = d₁ ∑_{i=1}^s π_i`. Let `q ∈ ℤ[X]` be monic
with `deg q` real roots counted with multiplicity, all in `(0, s d₁]`, such that every eigenvalue
of `Ψ` is a root of `q`. If `‖π_i x‖ ≤ U` for every `i`, then `‖x‖² ≤ (s d₁)^(deg q) U²`. -/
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
  sorry

/-- **Lemma 6.1(1)–(3)** (stabilizer fixed space, zero pseudo-reflections, spectrum, exact
Reid–Tai age, and determinant, unconditional). For `τ ∈ S_d` acting on `(ℂ^m)^d` by permuting the
`d` summands (`LinearMap.funLeft` / permutation matrix of `(r, j) ↦ (τ r, j)` on `Fin d × Fin m`):
1. The fixed space has dimension `m c` (`c = τ.partition.parts.card`, fixed points included), and
   for `m ≥ 2` and `τ ≠ 1` its codimension is `≥ 2` (in particular, `τ` is not a pseudo-reflection);
2. Its characteristic polynomial is `(∏_ℓ (X^ℓ - 1))^m`, every angle `θ ∈ reidTaiAngles τ m`
   satisfies `0 ≤ θ < 1`, its complex eigenvalue multiset is `{e^{2πiθ} : θ ∈ reidTaiAngles τ m}`,
   its exact Reid–Tai age is `(reidTaiAngles τ m).sum = m(d - c)/2`, and whenever `τ ≠ 1`,
   `age(τ) ≥ m/2` (`≥ 1` for `m ≥ 2`, `> 1` for `m ≥ 3`);
3. Its determinant is `(sgn τ)^m`, and every even power of its determinant equals `1`. -/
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
  sorry

end IsolatedPoints085Registry

end
