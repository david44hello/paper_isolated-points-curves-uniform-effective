/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/

module

public import IsolatedPoints085.ChowChart
public import IsolatedPoints085.PowerSumDegree
public import Mathlib.Algebra.CharZero.Infinite
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Data.Fintype.Perm
public import Mathlib.RingTheory.Polynomial.Vieta

/-!
# Set-theoretic injectivity of the Chow form on the chart `V_0` (Lemma 2.2(1))

Lemma 2.2(1) ("Unique factorization in `k[U_0, …, U_N]` gives
set-theoretic injectivity"). On the chart `V_0` a degree-`d` zero-cycle is given by
`y^{(1)}, …, y^{(d)} ∈ K^N`, and its affine Chow coordinates are the coefficients `c̃_γ(y)`
(`1 ≤ |γ| ≤ d`) of `∏_r (1 + ∑_j y^{(r)}_j u_j)` (`chowCoord`).

`chowCoord_eq_iff_perm`: in characteristic `0`, `c̃(y) = c̃(y')` if and only if `y'` is a
permutation of `y`.

Proof (no unique factorization needed). Equal coordinates give equal Chow forms, hence equal
elementary symmetric functions `e_k(L)` of the linear forms `L_r = ⟨y^{(r)}, u⟩` (degree-`k`
parts). Evaluating at `u = (1, t, …, t^{N-1})` for a natural `t` that separates the finitely
many points `y^{(r)}, y'^{(r)}` gives equal multisets `{⟨y^{(r)}, u⟩}` and `{⟨y'^{(r)}, u⟩}`
(a multiset is fixed by its elementary symmetric functions), hence equal multisets of points,
hence a permutation.
-/

@[expose] public section

namespace IsolatedPoints085

section SeparatingPairing

open Polynomial Finset

/-- The polynomial `∑ j, (p j - q j) X^j`. -/
private noncomputable def diffPoly {K : Type*} [Field K] {N : ℕ} (p q : Fin N → K) : K[X] :=
  ∑ j : Fin N, C (p j - q j) * X ^ (j : ℕ)

private lemma diffPoly_eval {K : Type*} [Field K] {N : ℕ} (p q : Fin N → K) (x : K) :
    (diffPoly p q).eval x = ∑ j, p j * x ^ (j : ℕ) - ∑ j, q j * x ^ (j : ℕ) := by
  simp [diffPoly, eval_finsetSum, sub_mul, Finset.sum_sub_distrib]

private lemma diffPoly_coeff {K : Type*} [Field K] {N : ℕ} (p q : Fin N → K) (j : Fin N) :
    (diffPoly p q).coeff (j : ℕ) = p j - q j := by
  rw [diffPoly, finsetSum_coeff, Finset.sum_eq_single j]
  · simp only [coeff_C_mul_X_pow, ↓reduceIte]
  · intro b _ hb
    rw [coeff_C_mul_X_pow]
    split_ifs with h
    · exact absurd (Fin.ext h).symm hb
    · rfl
  · intro hj
    exact absurd (Finset.mem_univ j) hj

private lemma diffPoly_ne_zero {K : Type*} [Field K] {N : ℕ} {p q : Fin N → K} (h : p ≠ q) :
    diffPoly p q ≠ 0 := by
  intro h0
  apply h
  funext j
  have hj := diffPoly_coeff p q j
  rw [h0, coeff_zero] at hj
  exact sub_eq_zero.1 hj.symm

/-- For finitely many points of `K^N` (`char K = 0`) some natural `t` makes the pairing with
`(1, t, t², …, t^{N-1})` injective on them. -/
theorem exists_nat_injOn_pairing {K : Type*} [Field K] [CharZero K] {N : ℕ}
    (T : Finset (Fin N → K)) :
    ∃ t : ℕ, Set.InjOn (fun p : Fin N → K => ∑ j, p j * (t : K) ^ (j : ℕ)) (T : Set (Fin N → K)) := by
  classical
  let P : K[X] := ∏ pq ∈ (T ×ˢ T).filter (fun pq => pq.1 ≠ pq.2), diffPoly pq.1 pq.2
  have hP0 : P ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro pq hpq
    exact diffPoly_ne_zero (Finset.mem_filter.1 hpq).2
  have hex : ∃ t : ℕ, P.eval (t : K) ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hP0
    apply eq_zero_of_infinite_isRoot
    refine Set.Infinite.mono ?_ (Set.infinite_range_of_injective (Nat.cast_injective (R := K)))
    rintro _ ⟨n, rfl⟩
    exact hall n
  obtain ⟨t, ht⟩ := hex
  refine ⟨t, ?_⟩
  intro p hp q hq hpq
  by_contra hne
  apply ht
  rw [eval_prod]
  apply Finset.prod_eq_zero (i := (p, q))
  · simp only [Finset.mem_filter, Finset.mem_product]
    exact ⟨⟨hp, hq⟩, hne⟩
  · rw [diffPoly_eval]
    exact sub_eq_zero.2 hpq

end SeparatingPairing

section MultisetEsymm

open Polynomial

/-- `∏ (X - C (-r))` over `t.map Neg.neg` is `∏ (X + C r)` over `t`. -/
private lemma prod_X_sub_C_map_neg {K : Type*} [Field K] (t : Multiset K) :
    ((t.map Neg.neg).map fun r => X - C r).prod = (t.map fun r => X + C r).prod := by
  rw [Multiset.map_map]
  congr 1
  refine Multiset.map_congr rfl fun r _ => ?_
  simp [sub_eq_add_neg]

/-- Over a field, a multiset is determined by its cardinality and its elementary symmetric
functions. -/
theorem multiset_eq_of_esymm_eq {K : Type*} [Field K] (s s' : Multiset K)
    (hcard : Multiset.card s = Multiset.card s') (h : ∀ k, s.esymm k = s'.esymm k) : s = s' := by
  have hprod : ((s.map Neg.neg).map fun r => X - C r).prod =
      ((s'.map Neg.neg).map fun r => X - C r).prod := by
    rw [prod_X_sub_C_map_neg, prod_X_sub_C_map_neg, Multiset.prod_X_add_C_eq_sum_esymm,
      Multiset.prod_X_add_C_eq_sum_esymm, hcard]
    simp only [h]
  have hroots := congrArg Polynomial.roots hprod
  rw [roots_multiset_prod_X_sub_C, roots_multiset_prod_X_sub_C] at hroots
  exact Multiset.map_injective neg_injective hroots

end MultisetEsymm

section PermOfMultiset

/-- Two `d`-tuples with the same multiset of values differ by a permutation of the indices. -/
theorem exists_perm_of_map_univ_eq {β : Type*} {d : ℕ} (y y' : Fin d → β)
    (h : Finset.univ.val.map y = Finset.univ.val.map y') :
    ∃ σ : Equiv.Perm (Fin d), y' = y ∘ σ := by
  classical
  have hc : ∀ b, Fintype.card {i // y' i = b} = Fintype.card {i // y i = b} := by
    intro b
    have hb := congrArg (Multiset.count b) h
    rw [Multiset.count_map, Multiset.count_map] at hb
    rw [Fintype.card_subtype, Fintype.card_subtype]
    have h1 : (Finset.univ.filter fun i => y' i = b) = Finset.univ.filter fun i => b = y' i := by
      simp only [eq_comm]
    have h2 : (Finset.univ.filter fun i => y i = b) = Finset.univ.filter fun i => b = y i := by
      simp only [eq_comm]
    rw [h1, h2]
    exact hb.symm
  exact ⟨Equiv.ofFiberEquiv fun b => Fintype.equivOfCardEq (hc b),
    funext fun a => (Equiv.ofFiberEquiv_map _ a).symm⟩

end PermOfMultiset

section ChowInjective

open MvPolynomial Finset

/-- A ring hom commutes with the elementary symmetric functions of a tuple. -/
theorem map_esymm_map_univ {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) {d : ℕ}
    (L : Fin d → R) (k : ℕ) :
    f ((univ.val.map L).esymm k) = (univ.val.map fun r => f (L r)).esymm k := by
  rw [Finset.esymm_map_val, Finset.esymm_map_val, map_sum]
  simp [map_prod]

/-- `f` injective on a set containing both multisets: equal images force equal multisets. -/
theorem multiset_eq_of_map_eq_of_injOn {α β : Type*} [Nonempty α] {f : α → β} {T : Set α}
    (hf : Set.InjOn f T) {s s' : Multiset α} (hs : ∀ x ∈ s, x ∈ T) (hs' : ∀ x ∈ s', x ∈ T)
    (h : s.map f = s'.map f) : s = s' := by
  have key : ∀ u : Multiset α, (∀ x ∈ u, x ∈ T) → (u.map f).map (Function.invFunOn f T) = u := by
    intro u hu
    rw [Multiset.map_map]
    conv_rhs => rw [← Multiset.map_id u]
    exact Multiset.map_congr rfl fun x hx => hf.leftInvOn_invFunOn (hu x hx)
  rw [← key s hs, ← key s' hs', h]

/-- The Chow form `∏_r (1 + ∑_j z_{rj} u_j)` has total degree at most `d`. -/
theorem totalDegree_chowForm_le {K : Type*} [Field K] {N d : ℕ} (z : Fin d → Fin N → K) :
    (∏ r, (1 + ∑ j, C (z r j) * X j) : MvPolynomial (Fin N) K).totalDegree ≤ d := by
  refine (totalDegree_finsetProd _ _).trans ?_
  have h1 : ∀ r, (1 + ∑ j, C (z r j) * X j : MvPolynomial (Fin N) K).totalDegree ≤ 1 := by
    intro r
    refine (totalDegree_add _ _).trans (max_le (by simp) ?_)
    refine totalDegree_finsetSum_le fun j _ => ?_
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    exact (totalDegree_X j).le
  calc ∑ r, (1 + ∑ j, C (z r j) * X j : MvPolynomial (Fin N) K).totalDegree
      ≤ ∑ _r : Fin d, 1 := Finset.sum_le_sum fun r _ => h1 r
    _ = d := by simp

/-- The constant term of the Chow form is `1`. -/
theorem coeff_zero_chowForm {K : Type*} [Field K] {N d : ℕ} (z : Fin d → Fin N → K) :
    (∏ r, (1 + ∑ j, C (z r j) * X j) : MvPolynomial (Fin N) K).coeff 0 = 1 := by
  rw [show ∀ p : MvPolynomial (Fin N) K, p.coeff 0 = constantCoeff p from fun p => rfl, map_prod]
  simp

/-- Equal Chow coordinates on `V_0` give equal Chow forms: the constant term is `1` and the
form has total degree `≤ d`. -/
theorem chowForm_eq_of_chowCoord_eq {K : Type*} [Field K] {N d : ℕ}
    {y y' : Fin d → Fin N → K} (h : chowCoord y = chowCoord y') :
    (∏ r, (1 + ∑ j, C (y r j) * X j) : MvPolynomial (Fin N) K) =
      ∏ r, (1 + ∑ j, C (y' r j) * X j) := by
  ext γ
  by_cases h0 : γ.degree = 0
  · have hγ : γ = 0 := (Finsupp.degree_eq_zero_iff γ).mp h0
    subst hγ
    rw [coeff_zero_chowForm, coeff_zero_chowForm]
  by_cases hd : γ.degree ≤ d
  · exact congrFun h ⟨γ, by omega, hd⟩
  · have hsum : γ.degree = ∑ i ∈ γ.support, γ i := rfl
    rw [coeff_eq_zero_of_totalDegree_lt ((totalDegree_chowForm_le y).trans_lt (by omega)),
      coeff_eq_zero_of_totalDegree_lt ((totalDegree_chowForm_le y').trans_lt (by omega))]

/-- **Lemma 2.2(1), set-theoretic injectivity on the chart `V_0`.** In characteristic `0`, two
`d`-tuples of points of `K^N` have the same affine Chow coordinates if and only if they differ
by a permutation: `ι_{N,d}` is injective on `Sym^d(𝔸^N)`. -/
theorem chowCoord_eq_iff_perm {K : Type*} [Field K] [CharZero K] {N d : ℕ}
    (y y' : Fin d → Fin N → K) :
    chowCoord y = chowCoord y' ↔ ∃ σ : Equiv.Perm (Fin d), y' = y ∘ σ := by
  constructor
  · intro h
    have hprod := chowForm_eq_of_chowCoord_eq h
    have hhom : ∀ z : Fin d → Fin N → K, ∀ r,
        (∑ j, C (z r j) * X j : MvPolynomial (Fin N) K).IsHomogeneous 1 :=
      fun z r => IsHomogeneous.sum _ _ _ fun j _ => (isHomogeneous_X (R := K) j).C_mul (z r j)
    have hes : ∀ k, (univ.val.map fun r => (∑ j, C (y r j) * X j : MvPolynomial (Fin N) K)).esymm k =
        (univ.val.map fun r => (∑ j, C (y' r j) * X j : MvPolynomial (Fin N) K)).esymm k := by
      intro k
      rw [← homogeneousComponent_prod_one_add _ (hhom y) k,
        ← homogeneousComponent_prod_one_add _ (hhom y') k, hprod]
    classical
    obtain ⟨t, ht⟩ := exists_nat_injOn_pairing (univ.image y ∪ univ.image y')
    have hab : (univ.val.map fun r => eval (fun j : Fin N => (t : K) ^ (j : ℕ))
          (∑ j, C (y r j) * X j)) =
        univ.val.map fun r => eval (fun j : Fin N => (t : K) ^ (j : ℕ)) (∑ j, C (y' r j) * X j) := by
      apply multiset_eq_of_esymm_eq
      · simp
      · intro k
        have := congrArg (eval fun j : Fin N => (t : K) ^ (j : ℕ)) (hes k)
        rwa [map_esymm_map_univ, map_esymm_map_univ] at this
    have hF : ∀ z : Fin d → Fin N → K,
        (univ.val.map z).map (fun p : Fin N → K => ∑ j, p j * (t : K) ^ (j : ℕ)) =
          univ.val.map fun r => eval (fun j : Fin N => (t : K) ^ (j : ℕ)) (∑ j, C (z r j) * X j) := by
      intro z
      rw [Multiset.map_map]
      exact Multiset.map_congr rfl fun r _ => by simp
    have hmem : ∀ z : Fin d → Fin N → K, (∀ r, z r ∈ univ.image y ∪ univ.image y') →
        ∀ x ∈ univ.val.map z, x ∈ ((univ.image y ∪ univ.image y' : Finset (Fin N → K)) :
          Set (Fin N → K)) := by
      intro z hz x hx
      obtain ⟨r, -, rfl⟩ := Multiset.mem_map.1 hx
      exact Finset.mem_coe.2 (hz r)
    have hyy : univ.val.map y = univ.val.map y' :=
      multiset_eq_of_map_eq_of_injOn ht (hmem y fun r => by simp) (hmem y' fun r => by simp)
        (by rw [hF, hF, hab])
    exact exists_perm_of_map_univ_eq y y' hyy
  · rintro ⟨σ, rfl⟩
    funext γ
    exact congrArg (fun p : MvPolynomial (Fin N) K => p.coeff γ.1)
      (Equiv.prod_comp σ fun r => (1 + ∑ j, C (y r j) * X j : MvPolynomial (Fin N) K)).symm

end ChowInjective

end IsolatedPoints085

end
