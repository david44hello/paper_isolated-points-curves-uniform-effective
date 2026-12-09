/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/

module

public import IsolatedPoints085.ChowChart
public import IsolatedPoints085.CutoutDegree
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Monad
public import Mathlib.Algebra.Order.Antidiag.Finsupp
public import Mathlib.Data.Finsupp.Weight
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs

/-!
# The degree bound `deg Q_β ≤ |β|` of Lemma 2.2, Step 2(b), in `N` variables

For `y^{(1)}, …, y^{(d)} ∈ K^N` (`K` of characteristic `0`) let `c̃_γ(y)` (`1 ≤ |γ| ≤ d`) be the
coefficient of `u^γ` in `∏_r (1 + ∑_j y^{(r)}_j u_j)` (`chowCoord`). For every multi-index `β`
with `|β| ≥ 1` there is `Q_β ∈ K[c̃_γ]` of total degree `≤ |β|` with
`p_β(y) = ∑_r (y^{(r)})^β = Q_β(c̃(y))` for all `y` (`powerSumDegreeBound`).

Proof. Write `s = |β|` and `L_r = ∑_j y^{(r)}_j u_j`. By the univariate case
(`psum_eq_aeval_esymm`) `∑_r L_r^s = Q_s(e_1(L), …, e_d(L))` with `deg Q_s ≤ s`, and
`e_k(L)` is the degree-`k` part `∑_{|γ| = k} c̃_γ u^γ` of `∏_r (1 + L_r)`. Replacing each `c̃_γ`
by a variable `z_γ` gives a generic polynomial in `u` whose coefficients have degree `≤ s` in
`z`. The coefficient of `u^β` in `∑_r L_r^s` is `multinomial(β) · p_β(y)`; divide in
characteristic `0`.
-/

@[expose] public section

namespace IsolatedPoints085

open MvPolynomial Finset

section CoeffDeg

variable {σ τ K : Type*} [CommRing K]

/-- Coefficientwise total degree bound is preserved by finite sums. -/
private theorem coeffDeg_sum {α : Type*} (s : Finset α)
    (f : α → MvPolynomial τ (MvPolynomial σ K)) {D : ℕ}
    (hf : ∀ a ∈ s, ∀ m, ((f a).coeff m).totalDegree ≤ D) (m : τ →₀ ℕ) :
    ((∑ a ∈ s, f a).coeff m).totalDegree ≤ D := by
  rw [coeff_sum]
  exact totalDegree_finsetSum_le (fun a ha => hf a ha m)

/-- Coefficientwise total degree bounds add under multiplication. -/
private theorem coeffDeg_mul {f g : MvPolynomial τ (MvPolynomial σ K)} {D E : ℕ}
    (hf : ∀ m, (f.coeff m).totalDegree ≤ D) (hg : ∀ m, (g.coeff m).totalDegree ≤ E)
    (m : τ →₀ ℕ) : ((f * g).coeff m).totalDegree ≤ D + E := by
  classical
  rw [coeff_mul]
  exact totalDegree_finsetSum_le
    (fun x _ => (totalDegree_mul _ _).trans (add_le_add (hf x.1) (hg x.2)))

private theorem coeffDeg_one (m : τ →₀ ℕ) :
    ((1 : MvPolynomial τ (MvPolynomial σ K)).coeff m).totalDegree ≤ 0 := by
  classical
  rw [coeff_one]
  split_ifs <;> simp

private theorem coeffDeg_pow {f : MvPolynomial τ (MvPolynomial σ K)} {D : ℕ}
    (hf : ∀ m, (f.coeff m).totalDegree ≤ D) (k : ℕ) :
    ∀ m, ((f ^ k).coeff m).totalDegree ≤ k * D := by
  induction k with
  | zero => intro m; simpa using coeffDeg_one m
  | succ k ih =>
    intro m
    rw [pow_succ, add_mul, one_mul]
    exact coeffDeg_mul ih hf m

private theorem coeffDeg_prod {α : Type*} (s : Finset α)
    (f : α → MvPolynomial τ (MvPolynomial σ K)) (d : α → ℕ)
    (hf : ∀ a ∈ s, ∀ m, ((f a).coeff m).totalDegree ≤ d a) :
    ∀ m, ((∏ a ∈ s, f a).coeff m).totalDegree ≤ ∑ a ∈ s, d a := by
  classical
  induction s using Finset.induction_on with
  | empty => intro m; simpa using coeffDeg_one m
  | insert a s ha ih =>
    intro m
    rw [prod_insert ha, sum_insert ha]
    exact coeffDeg_mul (hf a (mem_insert_self a s))
      (ih (fun b hb => hf b (mem_insert_of_mem hb))) m

private theorem coeffDeg_algebraMap {R₀ : Type*} [CommRing R₀] [Algebra R₀ K] (r : R₀)
    (m : τ →₀ ℕ) :
    ((algebraMap R₀ (MvPolynomial τ (MvPolynomial σ K)) r).coeff m).totalDegree ≤ 0 := by
  classical
  rw [MvPolynomial.algebraMap_apply, coeff_C]
  split_ifs
  · rw [MvPolynomial.algebraMap_apply, totalDegree_C]
  · simp

end CoeffDeg

/-- If every coefficient of every `G i` has total degree `≤ 1`, then every coefficient of
`P(G)` has total degree `≤ deg P`. -/
theorem totalDegree_coeff_aeval_le {R₀ K : Type*} [CommRing R₀] [CommRing K] [Algebra R₀ K]
    {ι σ τ : Type*} (P : MvPolynomial ι R₀) (G : ι → MvPolynomial τ (MvPolynomial σ K))
    (hG : ∀ i (m : τ →₀ ℕ), ((G i).coeff m).totalDegree ≤ 1) (m : τ →₀ ℕ) :
    ((aeval G P).coeff m).totalDegree ≤ P.totalDegree := by
  rw [aeval_def, eval₂_eq]
  refine coeffDeg_sum _ _ (fun d hd m' => ?_) m
  have h1 := coeffDeg_mul (coeffDeg_algebraMap (P.coeff d))
    (coeffDeg_prod d.support (fun i => G i ^ d i) (fun i => d i * 1)
      (fun i _ => coeffDeg_pow (hG i) (d i))) m'
  refine h1.trans ?_
  simp only [mul_one, zero_add]
  exact le_totalDegree hd

/-- Multinomial theorem, coefficient form: the coefficient of `u^β` in `(∑_j a_j u_j)^|β|`
is `multinomial(β) · ∏_j a_j^{β_j}`. -/
theorem coeff_linearForm_pow {K : Type*} [CommSemiring K] {N : ℕ} (a : Fin N → K)
    (β : Fin N →₀ ℕ) :
    ((∑ j, C (a j) * X j : MvPolynomial (Fin N) K) ^ β.degree).coeff β =
      (Nat.multinomial univ β : K) * ∏ j, a j ^ β j := by
  classical
  have hcoe : ∀ k : Fin N → ℕ, ⇑(∑ j, k j • Finsupp.single j 1 : Fin N →₀ ℕ) = k := by
    intro k
    funext i
    simp [Finsupp.single_apply]
  have hterm : ∀ k : Fin N → ℕ,
      ((Nat.multinomial univ k : MvPolynomial (Fin N) K) * ∏ j, (C (a j) * X j) ^ k j) =
        monomial (∑ j, k j • Finsupp.single j 1)
          ((Nat.multinomial univ k : K) * ∏ j, a j ^ k j) := by
    intro k
    simp_rw [C_mul_X_eq_monomial, monomial_pow, ← monomial_sum_prod,
      ← map_natCast (C : K →+* MvPolynomial (Fin N) K), C_mul_monomial]
  have hβ : (⇑β : Fin N → ℕ) ∈ piAntidiag univ β.degree := by
    simp [Finsupp.degree_eq_sum]
  rw [sum_pow_eq_sum_piAntidiag, coeff_sum, sum_eq_single_of_mem _ hβ]
  · rw [hterm, coeff_monomial, DFunLike.coe_injective (hcoe β)]
    simp
  · intro k _ hk
    rw [hterm, coeff_monomial, ite_eq_right_iff]
    intro h
    exact (hk (by rw [← h, hcoe])).elim

/-- If each `L r` is homogeneous of degree `1`, the degree-`k` homogeneous component of
`∏_r (1 + L r)` is the `k`-th elementary symmetric function of the `L r`. -/
theorem homogeneousComponent_prod_one_add {K : Type*} [CommRing K] {N d : ℕ}
    (L : Fin d → MvPolynomial (Fin N) K) (hL : ∀ r, (L r).IsHomogeneous 1) (k : ℕ) :
    homogeneousComponent k (∏ r, (1 + L r)) = (univ.val.map L).esymm k := by
  classical
  have hprod : ∀ t : Finset (Fin d), (∏ r ∈ t, L r).IsHomogeneous t.card := by
    intro t
    simpa using IsHomogeneous.prod t L (fun _ => 1) (fun r _ => hL r)
  rw [Finset.prod_one_add, map_sum, Finset.esymm_map_val, Finset.powersetCard_eq_filter,
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [homogeneousComponent_of_mem (hprod t)]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd h1.symm h2
  · exact absurd h2.symm h1
  · rfl

/-- The univariate case, in every commutative `ℚ`-algebra `S`:
`∑_r L_r^s = Q_s(e_1(L), …, e_d(L))`. -/
theorem sum_pow_eq_aeval_esymm_of_algebra {d s : ℕ} {Q : MvPolynomial (Fin d) ℚ}
    (hQ : aeval (fun k : Fin d => esymm (Fin d) ℚ (k.val + 1)) Q = psum (Fin d) ℚ s)
    {S : Type*} [CommRing S] [Algebra ℚ S] (L : Fin d → S) :
    ∑ r, L r ^ s = aeval (fun k : Fin d => (univ.val.map L).esymm (k.val + 1)) Q := by
  have h := AlgHom.congr_fun (comp_aeval (R := ℚ) (f := fun k : Fin d =>
    esymm (Fin d) ℚ (k.val + 1)) (aeval L)) Q
  rw [AlgHom.comp_apply, hQ] at h
  simp only [aeval_esymm_eq_multiset_esymm] at h
  rw [← h]
  simp [psum]

/-- The generic degree-`k` part of the Chow form on `V_0`: `∑_{|γ| = k} z_γ u^γ`, with the
variable `z_γ` for `1 ≤ |γ| ≤ d` and `0` otherwise. -/
noncomputable def genericChowPart (K : Type*) [Field K] (N d k : ℕ) :
    MvPolynomial (Fin N) (MvPolynomial (ChartIndex N d) K) :=
  ∑ γ ∈ finsuppAntidiag univ k,
    monomial γ (if h : 1 ≤ γ.degree ∧ γ.degree ≤ d then X ⟨γ, h⟩ else 0)

theorem coeff_genericChowPart (K : Type*) [Field K] (N d k : ℕ) (m : Fin N →₀ ℕ) :
    (genericChowPart K N d k).coeff m =
      if m.degree = k then (if h : 1 ≤ m.degree ∧ m.degree ≤ d then X ⟨m, h⟩ else 0)
      else 0 := by
  rw [genericChowPart, coeff_sum]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  by_cases hm : m.degree = k
  · have hmem : m ∈ finsuppAntidiag univ k := by
      rw [mem_finsuppAntidiag, ← Finsupp.degree_eq_sum]
      exact ⟨hm, subset_univ _⟩
    simp [hmem, hm]
  · have hmem : m ∉ finsuppAntidiag univ k := by
      rw [mem_finsuppAntidiag, ← Finsupp.degree_eq_sum]
      exact fun h => hm h.1
    simp [hmem, hm]

/-- Every coefficient of the generic part has total degree `≤ 1` (it is a variable or `0`). -/
theorem totalDegree_coeff_genericChowPart_le (K : Type*) [Field K] (N d k : ℕ)
    (m : Fin N →₀ ℕ) : ((genericChowPart K N d k).coeff m).totalDegree ≤ 1 := by
  rw [coeff_genericChowPart]
  split_ifs
  · exact (totalDegree_X _).le
  · simp
  · simp

/-- Specializing `z_γ ↦ c̃_γ(y)` turns the generic degree-`k` part (`1 ≤ k ≤ d`) into the
degree-`k` homogeneous component of `∏_r (1 + ∑_j y^{(r)}_j u_j)`. -/
theorem map_eval_genericChowPart {K : Type*} [Field K] {N d k : ℕ} (hk1 : 1 ≤ k) (hkd : k ≤ d)
    (y : Fin d → Fin N → K) :
    map (eval (chowCoord y)) (genericChowPart K N d k) =
      homogeneousComponent k (∏ r, (1 + ∑ j, C (y r j) * X j)) := by
  ext m
  rw [coeff_map, coeff_genericChowPart, coeff_homogeneousComponent]
  by_cases hm : m.degree = k
  · subst hm
    simp [hk1, hkd]
    exact eval_X _
  · simp [hm]

/-- A ring hom applied after a `ℚ`-polynomial substitution is the substitution of the images. -/
theorem map_aeval_rat {R S : Type*} [CommRing R] [CommRing S] [Algebra ℚ R] [Algebra ℚ S]
    {ι : Type*} (φ : R →+* S) (g : ι → R) (Q : MvPolynomial ι ℚ) :
    φ (aeval g Q) = aeval (fun i => φ (g i)) Q := by
  rw [map_aeval, aeval_def, coe_eval₂Hom]
  congr 1
  exact RingHom.ext_rat _ _

/-- **Lemma 2.2, Step 2(b), the degree bound `deg Q_β ≤ |β|`** (the predicate
`PowerSumDegreeBound`). In characteristic `0`, for every `β` with `|β| ≥ 1` there is
`Q_β ∈ K[c̃_γ : 1 ≤ |γ| ≤ d]` of total degree `≤ |β|` such that
`∑_r ∏_j (y^{(r)}_j)^{β_j} = Q_β(c̃(y))` for all `y`. -/
theorem powerSumDegreeBound (K : Type*) [Field K] [CharZero K] (N d : ℕ) :
    PowerSumDegreeBound K N d := by
  intro β hβ
  obtain ⟨Q₀, hdeg₀, hQ₀⟩ := psum_eq_aeval_esymm d β.degree hβ
  have hμ : ((Nat.multinomial univ β : ℕ) : K) ≠ 0 :=
    Nat.cast_ne_zero.2 (Nat.multinomial_pos _ _).ne'
  refine ⟨C ((Nat.multinomial univ β : K))⁻¹ *
      (aeval (fun k : Fin d => genericChowPart K N d (k.val + 1)) Q₀).coeff β, ?_, fun y => ?_⟩
  · refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    exact (totalDegree_coeff_aeval_le Q₀ _
      (fun k m => totalDegree_coeff_genericChowPart_le K N d _ m) β).trans hdeg₀
  · have hcomp : ∀ k : Fin d,
        map (eval (chowCoord y)) (genericChowPart K N d (k.val + 1)) =
          (univ.val.map fun r => ∑ j, C (y r j) * X j).esymm (k.val + 1) := by
      intro k
      have hk := k.isLt
      rw [map_eval_genericChowPart (by omega) (by omega) y,
        homogeneousComponent_prod_one_add _ (fun r => ?_)]
      exact IsHomogeneous.sum _ _ _ fun j _ => (isHomogeneous_X (R := K) j).C_mul (y r j)
    have hmap : map (eval (chowCoord y))
        (aeval (fun k : Fin d => genericChowPart K N d (k.val + 1)) Q₀) =
          ∑ r, (∑ j, C (y r j) * X j) ^ β.degree := by
      rw [map_aeval_rat]
      simp_rw [hcomp]
      exact (sum_pow_eq_aeval_esymm_of_algebra hQ₀ _).symm
    rw [map_mul, eval_C, ← coeff_map, hmap, coeff_sum]
    simp_rw [coeff_linearForm_pow]
    rw [← Finset.mul_sum, inv_mul_cancel_left₀ hμ]

end IsolatedPoints085

end
