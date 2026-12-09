/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/

module

public import IsolatedPoints085.ChartCutout
public import Mathlib.Algebra.MvPolynomial.Monad
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# The cutout weight on every chart `U_m` (Lemma 2.2, Part 2(b), all charts)

Lemma 2.2, Part 2: for `m = 0, 1, …, dN` the chart
`U_m = {H(1, m, …, m^N) ≠ 0}` is identified with `V_0` by `Sym^d(g_m)`, where `g_m` is the
unipotent matrix with `0`-th row `(1, m, …, m^N)` and rows `e_1, …, e_N`. A point
`x ∈ K^{N+1}` with `ℓ_m(x) = ∑_j m^j x_j ≠ 0` goes to `g_m x = (ℓ_m(x), x_1, …, x_N)`, with affine
coordinates `y'(x) = (x_1, …, x_N) / ℓ_m(x)`.

`chart_cutout_weight_all`: if `X ⊆ ℙ^N` is the zero set of homogeneous polynomials of degree
`≤ σ`, then on every chart `U_m` the image of `Sym^d X` is cut out in degree `≤ max(d + 1, dσ)`
(given Brill's equations, as in `chart_cutout_weight_of_brill`).

Proof: the image on `U_m` equals `symChart d G'` with `G' = {F(g_m^{-1}(1, y))}`, where
`g_m^{-1}(1, y) = (1 - ∑_i m^{i+1} y_i, y_1, …, y_N)` has degree-`1` entries, so `deg G' ≤ σ`;
homogeneity gives `F(x) = 0 ⟺ F(g_m^{-1}(1, y'(x))) = 0`.
-/

@[expose] public section

namespace IsolatedPoints085

open MvPolynomial Finset

/-- One monomial: substituting degree-`≤ 1` polynomials into `monomial μ a` gives total
degree at most `∑ i ∈ μ.support, μ i`. -/
private theorem totalDegree_aeval_monomial_le {K : Type*} [CommRing K] {σ τ : Type*}
    (φ : σ → MvPolynomial τ K) (hφ : ∀ i, (φ i).totalDegree ≤ 1) (μ : σ →₀ ℕ) (a : K) :
    (aeval φ (monomial μ a)).totalDegree ≤ μ.sum fun _ e => e := by
  rw [aeval_monomial, algebraMap_eq]
  calc (C a * μ.prod fun i k => φ i ^ k).totalDegree
      ≤ (C a).totalDegree + (μ.prod fun i k => φ i ^ k).totalDegree := totalDegree_mul _ _
    _ = (∏ i ∈ μ.support, φ i ^ μ i).totalDegree := by rw [totalDegree_C, zero_add]; rfl
    _ ≤ ∑ i ∈ μ.support, (φ i ^ μ i).totalDegree := totalDegree_finsetProd _ _
    _ ≤ ∑ i ∈ μ.support, μ i := Finset.sum_le_sum fun i _ =>
        (totalDegree_pow _ _).trans (mul_le_of_le_one_right (Nat.zero_le _) (hφ i))
    _ = μ.sum fun _ e => e := rfl

/-- Substituting polynomials of total degree `≤ 1` does not raise the total degree. -/
theorem totalDegree_aeval_le_of_le_one {K : Type*} [CommRing K] {σ τ : Type*}
    (F : MvPolynomial σ K) (φ : σ → MvPolynomial τ K) (hφ : ∀ i, (φ i).totalDegree ≤ 1) :
    (aeval φ F).totalDegree ≤ F.totalDegree := by
  conv_lhs => rw [F.as_sum, map_sum]
  exact totalDegree_finsetSum_le fun μ hμ =>
    (totalDegree_aeval_monomial_le φ hφ μ _).trans (le_totalDegree hμ)

/-- A homogeneous polynomial of degree `e` scales by `c ^ e`. -/
theorem eval_smul_of_isHomogeneous {K : Type*} [CommRing K] {σ : Type*} {F : MvPolynomial σ K}
    {e : ℕ} (hF : F.IsHomogeneous e) (c : K) (v : σ → K) :
    eval (c • v) F = c ^ e * eval v F := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun μ hμ => ?_
  have hdeg : ∑ i ∈ μ.support, μ i = e := by
    rw [← Finsupp.degree_apply, Finsupp.degree_eq_weight_one]
    exact hF (mem_support_iff.mp hμ)
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, hdeg]
  ring

/-- Evaluating after a substitution is evaluating at the evaluated substitutes. -/
theorem eval_aeval_eq {K : Type*} [CommRing K] {σ τ : Type*} (φ : σ → MvPolynomial τ K)
    (F : MvPolynomial σ K) (v : τ → K) :
    eval v (aeval φ F) = eval (fun i => eval v (φ i)) F := by
  rw [aeval_eq_bind₁]
  exact eval₂Hom_bind₁ _ _ _ _

/-- `ℓ_m(g_m^{-1}(1, y)) = 1`. -/
theorem chart_form_lift {K : Type*} [Field K] {N : ℕ} (m : ℕ) (y : Fin N → K) :
    ∑ j : Fin (N + 1), (m : K) ^ (j : ℕ) *
      (Fin.cons (1 - ∑ i : Fin N, (m : K) ^ ((i : ℕ) + 1) * y i) y : Fin (N + 1) → K) j = 1 := by
  rw [Fin.sum_univ_succ]
  simp

/-- `g_m^{-1}(1, y'(x)) = ℓ_m(x)⁻¹ • x` when `ℓ_m(x) ≠ 0`. -/
theorem chart_lift_normalize {K : Type*} [Field K] {N : ℕ} (m : ℕ) (x : Fin (N + 1) → K)
    (hl : ∑ j : Fin (N + 1), (m : K) ^ (j : ℕ) * x j ≠ 0) :
    (Fin.cons (1 - ∑ i : Fin N, (m : K) ^ ((i : ℕ) + 1) * (x i.succ / ∑ j : Fin (N + 1), (m : K) ^ (j : ℕ) * x j))
        (fun i => x i.succ / ∑ j : Fin (N + 1), (m : K) ^ (j : ℕ) * x j) : Fin (N + 1) → K) =
      (∑ j : Fin (N + 1), (m : K) ^ (j : ℕ) * x j)⁻¹ • x := by
  set l := ∑ j : Fin (N + 1), (m : K) ^ (j : ℕ) * x j with hl_def
  have hsplit : l = x 0 + ∑ i : Fin N, (m : K) ^ ((i : ℕ) + 1) * x i.succ := by
    rw [hl_def, Fin.sum_univ_succ]
    simp
  funext j
  refine Fin.cases ?_ (fun i => ?_) j
  · simp only [Fin.cons_zero, Pi.smul_apply, smul_eq_mul]
    have hs : ∑ i : Fin N, (m : K) ^ ((i : ℕ) + 1) * (x i.succ / l) =
        (∑ i : Fin N, (m : K) ^ ((i : ℕ) + 1) * x i.succ) / l := by
      rw [div_eq_mul_inv, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [div_eq_mul_inv, mul_assoc]
    have hx0 : x 0 = l - ∑ i : Fin N, (m : K) ^ ((i : ℕ) + 1) * x i.succ := by
      rw [hsplit]
      ring
    rw [hs, hx0, mul_sub, inv_mul_cancel₀ hl, div_eq_inv_mul]
  · simp only [Fin.cons_succ, Pi.smul_apply, smul_eq_mul]
    rw [div_eq_inv_mul]

/-- **Lemma 2.2, Part 2(b), on every chart `U_m`.** Let `K` be an algebraically closed field of
characteristic `0` and let `X ⊆ ℙ^N` be the zero set of a family `G` of homogeneous polynomials of
degree `≤ σ`. Given Brill's equations, for every `m` the image of `Sym^d X` in the chart `U_m` (in
the affine coordinates `y'(x) = (x_1, …, x_N)/ℓ_m(x)` of `g_m x`) is cut out in degree
`≤ max(d + 1, dσ)`. -/
theorem chart_cutout_weight_all {K : Type*} [Field K] [IsAlgClosed K] [CharZero K] {N d σ : ℕ} (m : ℕ)
    (hBrill : CutOutInWeightOn (d + 1) (Set.range (chowCoord (K := K) (N := N) (d := d))))
    (G : Set (MvPolynomial (Fin (N + 1)) K)) (hG : ∀ F ∈ G, ∃ e ≤ σ, F.IsHomogeneous e) :
    CutOutInWeightOn (max (d + 1) (d * σ))
      {c | ∃ x : Fin d → Fin (N + 1) → K,
        (∀ r, ∑ j : Fin (N + 1), (m : K) ^ (j : ℕ) * x r j ≠ 0) ∧ (∀ r, ∀ F ∈ G, eval (x r) F = 0) ∧
        chowCoord (fun r i => x r i.succ / ∑ j : Fin (N + 1), (m : K) ^ (j : ℕ) * x r j) = c} := by
  let φ : Fin (N + 1) → MvPolynomial (Fin N) K :=
    Fin.cons (1 - ∑ i : Fin N, C ((m : K) ^ ((i : ℕ) + 1)) * X i) X
  have hφeval : ∀ y : Fin N → K, (fun j => eval y (φ j)) =
      (Fin.cons (1 - ∑ i : Fin N, (m : K) ^ ((i : ℕ) + 1) * y i) y : Fin (N + 1) → K) := by
    intro y
    funext j
    refine Fin.cases ?_ (fun i => ?_) j <;> simp [φ]
  have hφdeg : ∀ j, (φ j).totalDegree ≤ 1 := by
    intro j
    refine Fin.cases ?_ (fun i => ?_) j
    · simp only [φ, Fin.cons_zero]
      refine (totalDegree_sub _ _).trans (max_le (by simp) ?_)
      refine totalDegree_finsetSum_le fun i _ => ?_
      refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_C, zero_add]
      exact (totalDegree_X i).le
    · simp only [φ, Fin.cons_succ]
      exact (totalDegree_X i).le
  have hdeg : ∀ f ∈ (fun F => aeval φ F) '' G, f.totalDegree ≤ σ := by
    rintro f ⟨F, hF, rfl⟩
    obtain ⟨e, he, hFe⟩ := hG F hF
    exact (totalDegree_aeval_le_of_le_one F φ hφdeg).trans (hFe.totalDegree_le.trans he)
  have hset : {c | ∃ x : Fin d → Fin (N + 1) → K,
        (∀ r, ∑ j : Fin (N + 1), (m : K) ^ (j : ℕ) * x r j ≠ 0) ∧ (∀ r, ∀ F ∈ G, eval (x r) F = 0) ∧
        chowCoord (fun r i => x r i.succ / ∑ j : Fin (N + 1), (m : K) ^ (j : ℕ) * x r j) = c} =
      symChart d ((fun F => aeval φ F) '' G) := by
    ext c
    simp only [symChart, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨x, hl, hx, rfl⟩
      refine ⟨fun r i => x r i.succ / ∑ j : Fin (N + 1), (m : K) ^ (j : ℕ) * x r j, fun r f hf => ?_, rfl⟩
      obtain ⟨F, hF, rfl⟩ := hf
      obtain ⟨e, -, hFe⟩ := hG F hF
      rw [eval_aeval_eq, hφeval, chart_lift_normalize m (x r) (hl r),
        eval_smul_of_isHomogeneous hFe, hx r F hF, mul_zero]
    · rintro ⟨y, hy, rfl⟩
      refine ⟨fun r => Fin.cons (1 - ∑ i : Fin N, (m : K) ^ ((i : ℕ) + 1) * y r i) (y r),
        fun r => ?_, fun r F hF => ?_, ?_⟩
      · rw [chart_form_lift]
        exact one_ne_zero
      · have h := hy r (aeval φ F) ⟨F, hF, rfl⟩
        rwa [eval_aeval_eq, hφeval] at h
      · congr 1
        funext r i
        rw [chart_form_lift]
        simp
  rw [hset]
  exact chart_cutout_weight_of_brill hBrill _ hdeg

end IsolatedPoints085

end
