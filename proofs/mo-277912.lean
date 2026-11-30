import OMAStatements.S_mo_277912
import Mathlib

namespace OMA.Sol277912

open OMA.S_mo_277912

theorem det_eq_blockDet {n r : ℕ} (A : Matrix (Idx n r) (Idx n r) ℂ)
    (hA : ∀ i j, ¬ Allowed i j → A i j = 0) : A.det = blockDet A := by
  classical
  unfold blockDet
  rw [Matrix.det_apply', Finset.sum_filter]
  refine Finset.sum_congr rfl ?_
  intro σ _
  split_ifs with h
  · rfl
  · obtain ⟨k, hk⟩ := not_forall.mp h
    have hz : ∏ k, A (σ k) k = 0 := Finset.prod_eq_zero (Finset.mem_univ k) (hA _ _ hk)
    rw [hz, mul_zero]

theorem norm_sign {α : Type*} [DecidableEq α] [Fintype α] (σ : Equiv.Perm α) :
    ‖((Equiv.Perm.sign σ : ℤ) : ℂ)‖ = 1 := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]

theorem adj_bound {n r : ℕ} (A : Matrix (Idx n r) (Idx n r) ℂ)
    (hA : ∀ i j, ¬ Allowed i j → A i j = 0) (i j : Idx n r) :
    ‖A.adjugate i j‖ ≤ cofactorBound A i j := by
  classical
  unfold cofactorBound
  rw [Matrix.adjugate_apply, Matrix.det_apply', Finset.sum_filter]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
  intro σ _
  rw [norm_mul, norm_sign, one_mul]
  split_ifs with h
  · have hij : σ i = j := by
      have h1 := h (σ.symm j)
      rw [if_pos (σ.apply_symm_apply j)] at h1
      rw [← h1, σ.apply_symm_apply]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), norm_mul, norm_prod]
    have e1 : (A.updateRow j (Pi.single i 1)) (σ i) i = 1 := by
      rw [hij, Matrix.updateRow_self, Pi.single_eq_same]
    rw [e1, norm_one, one_mul]
    refine le_of_eq (Finset.prod_congr rfl ?_)
    intro k hk
    have hki : k ≠ i := Finset.ne_of_mem_erase hk
    have hkj : σ k ≠ j := by
      intro hc
      exact hki (σ.injective (hc.trans hij.symm))
    rw [Matrix.updateRow_ne hkj]
  · unfold Matches at h
    obtain ⟨k, hk⟩ := not_forall.mp h
    have hz : (A.updateRow j (Pi.single i 1)) (σ k) k = 0 := by
      by_cases hkj : σ k = j
      · rw [if_pos hkj] at hk
        rw [hkj, Matrix.updateRow_self, Pi.single_eq_of_ne hk]
      · rw [if_neg hkj] at hk
        rw [Matrix.updateRow_ne hkj]
        exact hA _ _ hk
    have hz2 : ∏ k, (A.updateRow j (Pi.single i 1)) (σ k) k = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ k) hz
    rw [hz2, norm_zero]

end OMA.Sol277912

theorem OMA.solution : type_of% @OMA.S_mo_277912.main := by
  intro n r A hA hdet
  unfold OMA.S_mo_277912.frobeniusNorm
  apply Real.sqrt_le_sqrt
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  have hb : OMA.S_mo_277912.blockDet A = A.det := (OMA.Sol277912.det_eq_blockDet A hA).symm
  have hpos : 0 < ‖A.det‖ := norm_pos_iff.mpr hdet
  have he : ‖A⁻¹ i j‖ = ‖A.adjugate i j‖ / ‖A.det‖ := by
    rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul, norm_mul, norm_inv]
    field_simp
  rw [hb, he]
  refine pow_le_pow_left₀ (div_nonneg (norm_nonneg _) hpos.le) ?_ 2
  exact div_le_div_of_nonneg_right (OMA.Sol277912.adj_bound A hA i j) hpos.le
