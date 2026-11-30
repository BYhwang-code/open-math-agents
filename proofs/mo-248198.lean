import OMAStatements.S_mo_248198
import Mathlib

namespace MO248198

open Matrix Finset

/-- Pure real inequality: weights in `[0,1]` of total mass `k` against an antitone sequence. -/
theorem weighted_sum_le {N k : ℕ} (hk : k ≤ N) (μ : Fin N → ℝ) (hμ : Antitone μ)
    (w : Fin N → ℝ) (h0 : ∀ i, 0 ≤ w i) (h1 : ∀ i, w i ≤ 1) (hs : ∑ i, w i = (k : ℝ)) :
    ∑ i, μ i * w i ≤ ∑ i : Fin N, if (i : ℕ) < k then μ i else 0 := by
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · have hz : ∀ i, w i = 0 := by
      intro i
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => h0 i)).mp (by simpa using hs) i
        (Finset.mem_univ i)
    simp [hz]
  · set c : ℝ := μ ⟨k - 1, by omega⟩ with hc
    have hcount : ∑ i : Fin N, (if (i : ℕ) < k then (1 : ℝ) else 0) = k := by
      rw [Finset.sum_boole, Fin.card_filter_val_lt, Nat.min_eq_right hk]
    have key : ∀ i : Fin N, μ i * w i - (if (i : ℕ) < k then μ i else 0)
        ≤ c * (w i - (if (i : ℕ) < k then (1 : ℝ) else 0)) := by
      intro i
      by_cases hi : (i : ℕ) < k
      · have hmc : c ≤ μ i := hμ (by rw [Fin.le_def]; simp only; omega)
        simp only [hi, if_true]
        nlinarith [h1 i, h0 i]
      · have hmc : μ i ≤ c := hμ (by rw [Fin.le_def]; simp only; omega)
        simp only [hi, if_false]
        nlinarith [h1 i, h0 i]
    have := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => key i)
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, hs, hcount] at this
    linarith

/-- Trace of `Wᵀ D W` for diagonal `D`. -/
theorem trace_diag {n k : ℕ} (D : Fin n → ℝ) (W : Matrix (Fin n) (Fin k) ℝ) :
    (Wᵀ * diagonal D * W).trace = ∑ i, D i * ∑ j, (W i j) ^ 2 := by
  rw [Matrix.mul_assoc]
  simp only [trace, diag_apply, Matrix.mul_apply (M := Wᵀ)]
  simp only [diagonal_mul, transpose_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

theorem weights_sum {n k : ℕ} (W : Matrix (Fin n) (Fin k) ℝ) (hW : Wᵀ * W = 1) :
    ∑ i, ∑ j, (W i j) ^ 2 = (k : ℝ) := by
  rw [Finset.sum_comm]
  have h : ∀ j : Fin k, ∑ i, (W i j) ^ 2 = 1 := by
    intro j
    have := congrFun (congrFun hW j) j
    simp only [mul_apply, transpose_apply, one_apply_eq] at this
    rw [← this]
    exact Finset.sum_congr rfl fun i _ => by ring
  simp [h]

theorem weights_le_one {n k : ℕ} (W : Matrix (Fin n) (Fin k) ℝ) (hW : Wᵀ * W = 1) (i : Fin n) :
    ∑ j, (W i j) ^ 2 ≤ 1 := by
  set P : Matrix (Fin n) (Fin n) ℝ := W * Wᵀ with hP
  have hPP : P * P = P := by
    rw [hP]
    calc W * Wᵀ * (W * Wᵀ) = W * (Wᵀ * W) * Wᵀ := by simp only [Matrix.mul_assoc]
      _ = W * Wᵀ := by rw [hW, Matrix.mul_one]
  have hsymm : ∀ a b, P a b = P b a := by
    intro a b
    simp only [hP, mul_apply, transpose_apply]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hd : P i i = ∑ j, (W i j) ^ 2 := by
    simp only [hP, mul_apply, transpose_apply]
    exact Finset.sum_congr rfl fun j _ => by ring
  have h2 : P i i = ∑ l, (P i l) ^ 2 := by
    have := congrFun (congrFun hPP i) i
    rw [mul_apply] at this
    rw [← this]
    exact Finset.sum_congr rfl fun l _ => by rw [hsymm l i]; ring
  have h3 : (P i i) ^ 2 ≤ ∑ l, (P i l) ^ 2 :=
    Finset.single_le_sum (f := fun l => (P i l) ^ 2) (fun l _ => sq_nonneg _) (Finset.mem_univ i)
  rw [← hd]
  nlinarith

section Spectral

variable {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)

theorem Ut_mul_U : (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)ᵀ *
    (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) = 1 := by
  have h := Unitary.coe_star_mul_self hA.eigenvectorUnitary
  rwa [Matrix.star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at h

theorem U_mul_Ut : (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) *
    (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)ᵀ = 1 := by
  exact mul_eq_one_comm.mp (Ut_mul_U hA)

theorem spec : A = (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) *
    diagonal hA.eigenvalues * (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)ᵀ := by
  have h := hA.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at h
  have h2 : ((RCLike.ofReal : ℝ → ℝ) ∘ hA.eigenvalues) = hA.eigenvalues := by
    ext i; simp
  rwa [h2, Matrix.star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at h

theorem conj_cancel (U D : Matrix (Fin n) (Fin n) ℝ) (h : Uᵀ * U = 1) :
    Uᵀ * (U * D * Uᵀ) * U = D := by
  calc Uᵀ * (U * D * Uᵀ) * U = (Uᵀ * U) * D * (Uᵀ * U) := by simp only [Matrix.mul_assoc]
    _ = D := by rw [h, Matrix.one_mul, Matrix.mul_one]

theorem Ut_A_U : (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)ᵀ * A *
    (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) = diagonal hA.eigenvalues := by
  have h := spec hA
  have h2 := conj_cancel (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
    (diagonal hA.eigenvalues) (Ut_mul_U hA)
  rwa [← h] at h2

/-- The index equivalence used by Mathlib to define `eigenvalues` from `eigenvalues₀`. -/
noncomputable def idx (n : ℕ) : Fin (Fintype.card (Fin n)) ≃ Fin n :=
  Fintype.equivOfCardEq (Fintype.card_fin _)

theorem eigenvalues_idx (i : Fin (Fintype.card (Fin n))) :
    hA.eigenvalues (idx n i) = hA.eigenvalues₀ i := by
  unfold Matrix.IsHermitian.eigenvalues idx
  rw [Equiv.symm_apply_apply]

theorem upper (k : ℕ) (hk : k ≤ n) (V : Matrix (Fin n) (Fin k) ℝ) (hV : Vᵀ * V = 1) :
    (Vᵀ * A * V).trace ≤
      ∑ i : Fin (Fintype.card (Fin n)), if (i : ℕ) < k then hA.eigenvalues₀ i else 0 := by
  set U : Matrix (Fin n) (Fin n) ℝ := (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) with hU
  set W : Matrix (Fin n) (Fin k) ℝ := Uᵀ * V with hWdef
  have hW : Wᵀ * W = 1 := by
    rw [hWdef, transpose_mul, transpose_transpose]
    calc Vᵀ * U * (Uᵀ * V) = Vᵀ * (U * Uᵀ) * V := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hU, U_mul_Ut hA, Matrix.mul_one, hV]
  have htr : Vᵀ * A * V = Wᵀ * diagonal hA.eigenvalues * W := by
    rw [hWdef, transpose_mul, transpose_transpose]
    conv_lhs => rw [spec hA]
    simp only [Matrix.mul_assoc, hU]
  rw [htr, trace_diag]
  set w : Fin n → ℝ := fun i => ∑ j, (W i j) ^ 2 with hw
  have hre : ∑ i, hA.eigenvalues i * w i =
      ∑ i : Fin (Fintype.card (Fin n)), hA.eigenvalues₀ i * w (idx n i) := by
    rw [← Equiv.sum_comp (idx n) (fun i => hA.eigenvalues i * w i)]
    exact Finset.sum_congr rfl fun i _ => by rw [eigenvalues_idx]
  rw [hre]
  apply weighted_sum_le (by rw [Fintype.card_fin]; exact hk) _ hA.eigenvalues₀_antitone
  · intro i; exact Finset.sum_nonneg fun j _ => sq_nonneg _
  · intro i; exact weights_le_one W hW _
  · rw [Equiv.sum_comp (idx n) w]
    exact weights_sum W hW

theorem sum_castLE {N k : ℕ} (h : k ≤ N) (g : Fin N → ℝ) :
    ∑ j : Fin k, g (Fin.castLE h j) = ∑ i : Fin N, if (i : ℕ) < k then g i else 0 := by
  rw [← Finset.sum_filter]
  have hmap : (Finset.univ.filter fun i : Fin N => (i : ℕ) < k) =
      Finset.univ.map (Fin.castLEEmb h) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Fin.castLEEmb_apply]
    constructor
    · intro hi
      exact ⟨⟨i, hi⟩, by ext; rfl⟩
    · rintro ⟨j, rfl⟩
      exact j.isLt
  rw [hmap, Finset.sum_map]
  rfl

theorem attain (k : ℕ) (hk : k ≤ n) :
    ∃ V : Matrix (Fin n) (Fin k) ℝ, Vᵀ * V = 1 ∧
      (∑ i : Fin (Fintype.card (Fin n)), if (i : ℕ) < k then hA.eigenvalues₀ i else 0) =
        (Vᵀ * A * V).trace := by
  have hkN : k ≤ Fintype.card (Fin n) := by rw [Fintype.card_fin]; exact hk
  set U : Matrix (Fin n) (Fin n) ℝ := (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) with hU
  set f : Fin k → Fin n := fun j => idx n (Fin.castLE hkN j) with hf
  have hfinj : Function.Injective f := by
    intro a b hab
    exact Fin.castLE_injective hkN ((idx n).injective hab)
  refine ⟨U.submatrix id f, ?_, ?_⟩
  · rw [transpose_submatrix, ← submatrix_mul _ _ f id f Function.bijective_id, hU, Ut_mul_U hA,
      submatrix_one f hfinj]
  · rw [transpose_submatrix]
    have h1 : Uᵀ.submatrix f id * A * U.submatrix id f = (Uᵀ * A * U).submatrix f f := by
      rw [submatrix_mul _ _ f id f Function.bijective_id,
        submatrix_mul _ _ f id id Function.bijective_id, submatrix_id_id]
    rw [h1, hU, Ut_A_U hA]
    simp only [trace, diag_apply, submatrix_apply, diagonal_apply_eq]
    rw [← sum_castLE hkN]
    exact Finset.sum_congr rfl fun j _ => by rw [hf]; exact (eigenvalues_idx hA _).symm

end Spectral

end MO248198

theorem OMA.solution : type_of% @OMA.S_mo_248198.main := by
  intro n k A hA hk
  refine ⟨?_, ?_⟩
  · obtain ⟨V, hV, ht⟩ := MO248198.attain hA k hk
    exact ⟨V, hV, ht⟩
  · rintro t ⟨V, hV, rfl⟩
    exact MO248198.upper hA k hk V hV
