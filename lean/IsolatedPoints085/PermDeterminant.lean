/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/

module

public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.GroupTheory.Perm.Sign

/-!
# The determinant of a stabilizer element on `T_p X^d` (Lemma 6.1(3))

At a point `p ∈ X^d` of a smooth variety `X` of dimension `m`, an element `τ` of the stabilizer
`G_p ⊆ S_d` acts on `T_p X^d = (k^m)^d` by permuting the `d` summands. In the basis
`e_{r,j}` (`r ∈ Fin d`, `j ∈ Fin m`) this is the permutation matrix of
`(r, j) ↦ (τ r, j)`, i.e. of `Equiv.prodCongrLeft (fun _ => τ)` on `Fin d × Fin m`.

Lemma 6.1(3) says `det(τ | T_p X^d) = (sgn τ)^m ∈ {±1}`; hence every even power of the
determinant is `1`, which is what makes `2 r₀ K_{Sym^d X}` Cartier.
-/

@[expose] public section

namespace IsolatedPoints085

/-- **Lemma 6.1(3)**. The permutation `τ ∈ S_d` acting on `(K^m)^d` by permuting the `d`
summands (the matrix of `(r, j) ↦ (τ r, j)` on `Fin d × Fin m`) has determinant `(sgn τ)^m`. -/
theorem perm_action_det (K : Type*) [CommRing K] {d m : ℕ} (τ : Equiv.Perm (Fin d)) :
    (Equiv.Perm.permMatrix K (Equiv.prodCongrLeft fun _ : Fin m => τ)).det =
      (((Equiv.Perm.sign τ ^ m : ℤˣ) : ℤ) : K) := by
  rw [Matrix.det_permutation, Equiv.Perm.sign_prodCongrLeft, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]

/-- **Lemma 6.1(3)**, consequence. Every even power of `det(τ | (K^m)^d)` is `1`. -/
theorem perm_action_det_pow_even (K : Type*) [CommRing K] {d m : ℕ} (τ : Equiv.Perm (Fin d))
    (r : ℕ) : (Equiv.Perm.permMatrix K (Equiv.prodCongrLeft fun _ : Fin m => τ)).det ^ (2 * r) = 1 := by
  rw [perm_action_det, pow_mul, ← Int.cast_pow, ← Units.val_pow_eq_pow_val, Int.units_sq,
    Units.val_one, Int.cast_one, one_pow]

end IsolatedPoints085

end
