import OMAStatements.S_mo_315293
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_315293.main) := by
  intro h
  let A : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, 0]
  have hA2 : A * A = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, Matrix.mul_apply, Fin.sum_univ_two]
  have hns : ¬ A.IsSymm := by
    intro hs
    have := congrFun (congrFun hs 0) 1
    simp [A, Matrix.transpose_apply] at this
  have hsp : A.charpoly.Splits := by
    have hc : A.charpoly = Polynomial.X * Polynomial.X := by
      rw [Matrix.charpoly_fin_two]
      simp [A, Matrix.trace_fin_two, Matrix.det_fin_two, sq]
    rw [hc]
    exact (Polynomial.Splits.X).mul (Polynomial.Splits.X)
  obtain ⟨P, hP⟩ := h 2 A hns hsp
  set S := P.val * A * (P⁻¹).val with hS
  have hSS : S * S = 0 := by
    have : S * S = P.val * (A * ((P⁻¹).val * P.val) * A) * (P⁻¹).val := by
      simp only [hS, Matrix.mul_assoc]
    rw [this, Units.inv_mul, Matrix.mul_one, hA2]; simp
  have hS0 : S = 0 := by
    have h1 : S.transpose * S = 0 := by rw [hP.eq]; exact hSS
    have h2 : S.conjTranspose * S = 0 := by
      rwa [Matrix.conjTranspose_eq_transpose_of_trivial]
    exact Matrix.conjTranspose_mul_self_eq_zero.mp h2
  have hA0 : A = 0 := by
    have : A = (P⁻¹).val * S * P.val := by
      simp only [hS, Matrix.mul_assoc]
      rw [Units.inv_mul, Matrix.mul_one, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
    rw [this, hS0]; simp
  have := congrFun (congrFun hA0 0) 1
  simp [A] at this
