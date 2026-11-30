import OMAStatements.S_mo_229434
import Mathlib

namespace MO229434

open Matrix Polynomial OMA.S_mo_229434

/-- Bilinear expansion of a determinant in two distinct rows. -/
theorem det_two_rows {R : Type*} [CommRing R] {V : Type*} [Fintype V] [DecidableEq V]
    (M : Matrix V V R) {u v : V} (huv : u ≠ v) (a : R) (x y : V → R) :
    ((M.updateRow u (M u + a • x)).updateRow v (M v + a • y)).det =
      M.det + a * (M.updateRow u x).det + a * (M.updateRow v y).det
        + a * a * ((M.updateRow u x).updateRow v y).det := by
  rw [det_updateRow_add, det_updateRow_smul]
  rw [updateRow_comm _ huv, updateRow_comm _ huv (M u + a • x) y]
  rw [det_updateRow_add, det_updateRow_smul, det_updateRow_add, det_updateRow_smul]
  rw [updateRow_eq_self, updateRow_comm _ huv.symm y (M u), updateRow_comm _ huv.symm y x]
  simp only [updateRow_eq_self]
  ring

/-- Swapping two unit rows changes the sign. -/
theorem det_swap_unit_rows {R : Type*} [CommRing R] {V : Type*} [Fintype V] [DecidableEq V]
    (M : Matrix V V R) {u v : V} (huv : u ≠ v) :
    ((M.updateRow u (Pi.single v 1)).updateRow v (Pi.single u 1)).det =
      -((M.updateRow u (Pi.single u 1)).updateRow v (Pi.single v 1)).det := by
  have h : (M.updateRow u (Pi.single v 1)).updateRow v (Pi.single u 1) =
      ((M.updateRow u (Pi.single u 1)).updateRow v (Pi.single v 1)).submatrix
        (Equiv.swap u v) id := by
    ext i j
    simp only [submatrix_apply, id, updateRow_apply]
    by_cases hiu : i = u
    · subst hiu
      simp [huv]
    · by_cases hiv : i = v
      · subst hiv
        simp [huv]
      · simp [hiu, hiv, Equiv.swap_apply_of_ne_of_ne hiu hiv]
  rw [h, det_permute, Equiv.Perm.sign_swap huv]
  simp

theorem charmatrix_changeEdge {V : Type} [Fintype V] [DecidableEq V]
    (A : Matrix V V ℤ) {u v : V} (huv : u ≠ v) (t : ℤ) :
    (changeEdge A u v t).charmatrix =
      (A.charmatrix.updateRow u (A.charmatrix u + (-C t) • Pi.single v 1)).updateRow v
        (A.charmatrix v + (-C t) • Pi.single u 1) := by
  ext i j
  simp only [charmatrix_apply, changeEdge, updateRow_apply, Pi.add_apply, Pi.smul_apply,
    Pi.single_apply, smul_eq_mul]
  by_cases hiu : i = u
  · subst hiu
    by_cases hjv : j = v
    · subst hjv
      simp [huv]
      ring
    · simp [huv, hjv]
  · by_cases hiv : i = v
    · subst hiv
      by_cases hju : j = u
      · subst hju
        simp [huv.symm]
        ring
      · simp [hju, hiu]
    · simp [hiu, hiv]

theorem key {V : Type} [Fintype V] [DecidableEq V]
    (A : Matrix V V ℤ) {u v : V} (huv : u ≠ v) (t : ℤ) (ht : t * t = 1) :
    (changeEdge A u v t).charpoly =
      A.charpoly - C t * (A.charmatrix.adjugate u v + A.charmatrix.adjugate v u)
        - deletedMinor A.charmatrix u v := by
  have hC : (C t : ℤ[X]) * C t = 1 := by rw [← C_mul, ht, C_1]
  unfold Matrix.charpoly deletedMinor
  rw [charmatrix_changeEdge A huv t, det_two_rows _ huv, det_swap_unit_rows _ huv,
    adjugate_apply, adjugate_apply]
  linear_combination
    (-((A.charmatrix.updateRow u (Pi.single u 1)).updateRow v (Pi.single v 1)).det) * hC

theorem edgeUpdate_of_ne {V : Type} [Fintype V] [DecidableEq V]
    (A : Matrix V V ℤ) {u v : V} (huv : u ≠ v) : edgeUpdate A u v := by
  unfold edgeUpdate
  apply key A huv
  split_ifs <;> norm_num

end MO229434

theorem OMA.solution : type_of% @OMA.S_mo_229434.main := by
  refine ⟨?_, ?_⟩
  · intro n B _ _ i j
    exact MO229434.edgeUpdate_of_ne _ Sum.inl_ne_inr
  · intro V _ _ m part A _ _ _ u v huv
    exact MO229434.edgeUpdate_of_ne A (fun h => huv (by rw [h]))
