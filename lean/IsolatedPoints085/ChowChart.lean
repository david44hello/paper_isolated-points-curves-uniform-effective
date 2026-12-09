/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/

module

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Data.Finsupp.Weight
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import IsolatedPoints085.PowerSumCutout

/-!
# The cutout weight of `Sym^d X` on the chart `V_0` (Lemma 2.2, Part 2(b))

On the chart `V_0 = {c_{(d,0,…,0)} ≠ 0}` of `ℙ^{M(N,d)}` the affine coordinates of the Chow
form of `E = [x^(1)] + ⋯ + [x^(d)]` (all `x^(r)_0 ≠ 0`, normalized to `y^(r) ∈ K^N`) are the
coefficients `c̃_γ` (`1 ≤ |γ| ≤ d`) of `∏_r (1 + ∑_j y^(r)_j u_j)`; this is `chowCoord y`.
`Split_d(ℙ^N) ∩ V_0` is the set of all such coordinate vectors.

Step 2(b) of Lemma 2.2: if `X ∩ {x_0 ≠ 0}` is cut out by polynomials `f` of degree `≤ σ`,
then, inside `Split_d ∩ V_0`, the image of `Sym^d X` is cut out by the polynomials
`R_{f,j} = ∑_β a_{f,j,β} Q_β` (`1 ≤ j ≤ d`) of degree `≤ jσ ≤ dσ`, where
`p_β(y) = ∑_r (y^(r))^β = Q_β(c̃)` with `deg Q_β ≤ |β|`.

`chart_cutout_weight` proves Lemma 2.2(2)(b) on `V_0` in the cutout-weight language of the
cited archive (`CutOutInWeightOn` is its `CutOutInWeight` for an arbitrary index type of
coordinates), taking two inputs as explicit named hypotheses:
* `hBrill` — Step 2(a), Brill's equations (cited: Brill, Gordan; Gelfand–Kapranov–Zelevinsky):
  `Split_d ∩ V_0` is cut out in degree `≤ d + 1`;
* `hD2 : PowerSumDegreeBound K N d` — the degree bound `deg Q_β ≤ |β|` of Step 2(b).
The equivalence `R_{f,1} = ⋯ = R_{f,d} = 0 ⟺ f(y^(r)) = 0 for all r` is proved here
(`power_sums_eq_zero_iff`, Newton's identities in characteristic `0`).
-/

@[expose] public section

namespace IsolatedPoints085

open MvPolynomial Finset

/-- Multi-indices `γ` with `1 ≤ |γ| ≤ d`: the coordinates of the chart `V_0`. -/
def ChartIndex (N d : ℕ) : Type := {γ : Fin N →₀ ℕ // 1 ≤ γ.degree ∧ γ.degree ≤ d}

/-- The affine Chow coordinates `c̃_γ(y)`: the coefficient of `u^γ` in
`∏_r (1 + ∑_j y^(r)_j u_j)`. -/
noncomputable def chowCoord {K : Type*} [Field K] {N d : ℕ} (y : Fin d → Fin N → K)
    (γ : ChartIndex N d) : K :=
  (∏ r, (1 + ∑ j, C (y r j) * X j) : MvPolynomial (Fin N) K).coeff γ.1

/-- The cited archive's `CutOutInWeight`, for an arbitrary index type `ι` of coordinates:
`S ⊆ K^ι` is the common zero set of a family of polynomials of total degree `≤ δ`. -/
def CutOutInWeightOn {ι K : Type*} [Field K] (δ : ℕ) (S : Set (ι → K)) : Prop :=
  ∃ T : Set (MvPolynomial ι K), (∀ A ∈ T, A.totalDegree ≤ δ) ∧ S = {x | ∀ A ∈ T, eval x A = 0}

/-- Lemma 2.2, Step 2(b), the degree bound: for every `β` with `|β| ≥ 1`, the power sum
`p_β(y) = ∑_r (y^(r))^β` is a polynomial `Q_β` of total degree `≤ |β|` in the coordinates
`c̃_γ(y)`. -/
def PowerSumDegreeBound (K : Type*) [Field K] (N d : ℕ) : Prop :=
  ∀ β : Fin N →₀ ℕ, 1 ≤ β.degree → ∃ Q : MvPolynomial (ChartIndex N d) K,
    Q.totalDegree ≤ β.degree ∧ ∀ y : Fin d → Fin N → K, ∑ r, ∏ j, y r j ^ β j = eval (chowCoord y) Q

/-- The image of `Sym^d X` in the chart `V_0`, for `X ∩ {x_0 ≠ 0}` the zero set of `F`. -/
def symChart {K : Type*} [Field K] {N : ℕ} (d : ℕ) (F : Set (MvPolynomial (Fin N) K)) :
    Set (ChartIndex N d → K) :=
  {c | ∃ y : Fin d → Fin N → K, (∀ r, ∀ f ∈ F, eval (y r) f = 0) ∧ chowCoord y = c}

/-- The degree bound extended to `β = 0` by `Q_0 = d`. -/
theorem powerSum_poly_all {K : Type*} [Field K] {N d : ℕ} (hD2 : PowerSumDegreeBound K N d)
    (β : Fin N →₀ ℕ) : ∃ Q : MvPolynomial (ChartIndex N d) K,
      Q.totalDegree ≤ β.degree ∧ ∀ y : Fin d → Fin N → K,
        ∑ r, ∏ j, y r j ^ β j = eval (chowCoord y) Q := by
  by_cases hβ : 1 ≤ β.degree
  · exact hD2 β hβ
  · refine ⟨C (d : K), by rw [totalDegree_C]; exact Nat.zero_le _, fun y => ?_⟩
    have h0 : β = 0 := (Finsupp.degree_eq_zero_iff β).mp (by omega)
    simp [h0]

/-- `R_{f,j}`: a polynomial in the chart coordinates of degree `≤ deg (f^j)` whose value at
`c̃(y)` is `∑_r f(y^(r))^j`. -/
theorem exists_R {K : Type*} [Field K] {N d : ℕ} (hD2 : PowerSumDegreeBound K N d)
    (g : MvPolynomial (Fin N) K) : ∃ R : MvPolynomial (ChartIndex N d) K,
      R.totalDegree ≤ g.totalDegree ∧ ∀ y : Fin d → Fin N → K,
        eval (chowCoord y) R = ∑ r, eval (y r) g := by
  choose Q hQdeg hQ using powerSum_poly_all hD2
  refine ⟨∑ β ∈ g.support, C (g.coeff β) * Q β, ?_, fun y => ?_⟩
  · refine totalDegree_finsetSum_le fun β hβ => ?_
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    exact (hQdeg β).trans (le_totalDegree hβ)
  · rw [map_sum]
    simp only [map_mul, eval_C]
    calc ∑ β ∈ g.support, g.coeff β * eval (chowCoord y) (Q β)
        = ∑ β ∈ g.support, ∑ r, g.coeff β * ∏ j, y r j ^ β j := by
          refine Finset.sum_congr rfl fun β _ => ?_
          rw [← hQ β y, Finset.mul_sum]
      _ = ∑ r, eval (y r) g := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [eval_eq']

/-- **Lemma 2.2, Part 2(b)** on the chart `V_0`, in the cutout-weight language.
Let `K` be an algebraically closed field of characteristic `0`, and let `X ∩ {x_0 ≠ 0} ⊆ K^N` be
the zero set of a family `F` of polynomials of total degree `≤ σ`. Given Brill's equations
(`Split_d ∩ V_0` is cut out in degree `≤ d + 1`) and the degree bound `deg Q_β ≤ |β|`, the image of
`Sym^d X` in `V_0` is cut out in degree `≤ max(d + 1, dσ)`. -/
theorem chart_cutout_weight {K : Type*} [Field K] [IsAlgClosed K] [CharZero K] {N d σ : ℕ}
    (hBrill : CutOutInWeightOn (d + 1) (Set.range (chowCoord (K := K) (N := N) (d := d))))
    (hD2 : PowerSumDegreeBound K N d)
    (F : Set (MvPolynomial (Fin N) K)) (hF : ∀ f ∈ F, f.totalDegree ≤ σ) :
    CutOutInWeightOn (max (d + 1) (d * σ)) (symChart d F) := by
  obtain ⟨TB, hTBdeg, hTB⟩ := hBrill
  choose R hRdeg hR using exists_R hD2
  let TR : Set (MvPolynomial (ChartIndex N d) K) :=
    {A | ∃ f ∈ F, ∃ j ∈ Icc 1 d, A = R (f ^ j)}
  refine ⟨TB ∪ TR, ?_, ?_⟩
  · rintro A (hA | ⟨f, hf, j, hj, rfl⟩)
    · exact (hTBdeg A hA).trans (le_max_left _ _)
    · rw [mem_Icc] at hj
      calc (R (f ^ j)).totalDegree ≤ (f ^ j).totalDegree := hRdeg _
        _ ≤ j * f.totalDegree := totalDegree_pow f j
        _ ≤ d * σ := Nat.mul_le_mul hj.2 (hF f hf)
        _ ≤ max (d + 1) (d * σ) := le_max_right _ _
  · ext c
    simp only [symChart, Set.mem_ofPred_eq, Set.mem_union]
    constructor
    · rintro ⟨y, hy, rfl⟩ A (hA | ⟨f, hf, j, hj, rfl⟩)
      · have hc : chowCoord y ∈ Set.range (chowCoord (K := K) (N := N) (d := d)) := ⟨y, rfl⟩
        rw [hTB] at hc
        exact hc A hA
      · rw [hR, mem_Icc] at *
        simp only [map_pow, hy _ f hf]
        rw [Finset.sum_eq_zero]
        intro r _
        exact zero_pow (by omega)
    · intro hall
      have hc : c ∈ Set.range (chowCoord (K := K) (N := N) (d := d)) := by
        rw [hTB]
        exact fun A hA => hall A (Or.inl hA)
      obtain ⟨y, rfl⟩ := hc
      refine ⟨y, fun r f hf => ?_, rfl⟩
      have hps : ∀ j ∈ Icc 1 d, ∑ r, eval (y r) f ^ j = 0 := by
        intro j hj
        have h := hall (R (f ^ j)) (Or.inr ⟨f, hf, j, hj, rfl⟩)
        rw [hR] at h
        simpa only [map_pow] using h
      exact (power_sum_cutout (fun v => eval v f) y).mp hps r

end IsolatedPoints085

end
