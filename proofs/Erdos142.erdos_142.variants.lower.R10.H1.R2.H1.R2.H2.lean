import OMAReductions.R_Erdos142_erdos_142_variants_lower_R10_H1_R2_H1_R2
import Mathlib

/-! The cubed logarithm increment is bounded by its derivative scale on each dyadic shell. -/

namespace E142L

/-- Mean-value style bound for the cube: if `0 ≤ a ≤ b ≤ M` and `b - a ≤ d`
then `b ^ 3 - a ^ 3 ≤ 3 * M ^ 2 * d`. -/
theorem cube_diff_le {a b d M : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hd : b - a ≤ d)
    (hM : b ≤ M) : b ^ 3 - a ^ 3 ≤ 3 * M ^ 2 * d := by
  have hb : 0 ≤ b := le_trans ha hab
  have h1 : b ^ 3 - a ^ 3 = (b - a) * (b ^ 2 + a * b + a ^ 2) := by ring
  have h2 : b ^ 2 + a * b + a ^ 2 ≤ 3 * M ^ 2 := by nlinarith
  have h3 : 0 ≤ b ^ 2 + a * b + a ^ 2 := by positivity
  have h4 : 0 ≤ d := le_trans (sub_nonneg.mpr hab) hd
  rw [h1]
  calc (b - a) * (b ^ 2 + a * b + a ^ 2) ≤ d * (3 * M ^ 2) := mul_le_mul hd h2 h3 h4
    _ = 3 * M ^ 2 * d := by ring

theorem log_two_le_one : Real.log 2 ≤ 1 := by
  have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
  linarith

/-- The explicit logarithmic increment bound on each dyadic shell. -/
theorem log_cube_increment (x : ℕ) :
    Real.log ((x + 1 : ℕ) : ℝ) ^ 3 - Real.log (x : ℝ) ^ 3 ≤
      10 * ((Nat.log2 x : ℝ) + 1) ^ 2 / 2 ^ Nat.log2 x := by
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · have h0 : Nat.log2 0 = 0 := by simp
    rw [h0]
    norm_num
  · have hL1 : 2 ^ Nat.log2 x ≤ x := Nat.log2_self_le hx.ne'
    have hL2 : x < 2 ^ (Nat.log2 x + 1) := Nat.lt_log2_self
    generalize Nat.log2 x = L at hL1 hL2 ⊢
    have hxr : (0 : ℝ) < (x : ℝ) := by exact_mod_cast hx
    have hx1 : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
    have hpow : (0 : ℝ) < (2 : ℝ) ^ L := by positivity
    have hL1r : (2 : ℝ) ^ L ≤ (x : ℝ) := by exact_mod_cast hL1
    have hL2r : ((x + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (L + 1) := by exact_mod_cast hL2
    have hcast : ((x + 1 : ℕ) : ℝ) = (x : ℝ) + 1 := by push_cast; ring
    have hx1r : (0 : ℝ) < ((x + 1 : ℕ) : ℝ) := by rw [hcast]; linarith
    -- a = log x ≥ 0
    have ha : 0 ≤ Real.log (x : ℝ) := Real.log_nonneg hx1
    -- a ≤ b
    have hab : Real.log (x : ℝ) ≤ Real.log ((x + 1 : ℕ) : ℝ) :=
      Real.log_le_log hxr (by rw [hcast]; linarith)
    -- b - a ≤ 1 / 2 ^ L
    have hd : Real.log ((x + 1 : ℕ) : ℝ) - Real.log (x : ℝ) ≤ 1 / (2 : ℝ) ^ L := by
      have hdiv : (0 : ℝ) < ((x + 1 : ℕ) : ℝ) / (x : ℝ) := div_pos hx1r hxr
      have h := Real.log_le_sub_one_of_pos hdiv
      rw [Real.log_div hx1r.ne' hxr.ne'] at h
      have h5 : ((x + 1 : ℕ) : ℝ) / (x : ℝ) - 1 = 1 / (x : ℝ) := by
        rw [hcast]; field_simp; ring
      rw [h5] at h
      exact le_trans h (one_div_le_one_div_of_le hpow hL1r)
    -- b ≤ L + 1
    have hM : Real.log ((x + 1 : ℕ) : ℝ) ≤ (L : ℝ) + 1 := by
      have h := Real.log_le_log hx1r hL2r
      rw [Real.log_pow] at h
      have hl : (0 : ℝ) ≤ ((L + 1 : ℕ) : ℝ) := by positivity
      have h6 : ((L + 1 : ℕ) : ℝ) * Real.log 2 ≤ ((L + 1 : ℕ) : ℝ) * 1 :=
        mul_le_mul_of_nonneg_left log_two_le_one hl
      have h7 : ((L + 1 : ℕ) : ℝ) = (L : ℝ) + 1 := by push_cast; ring
      rw [h7] at h h6
      linarith
    have hmain := cube_diff_le ha hab hd hM
    have hfin : 3 * ((L : ℝ) + 1) ^ 2 * (1 / (2 : ℝ) ^ L) ≤
        10 * ((L : ℝ) + 1) ^ 2 / (2 : ℝ) ^ L := by
      rw [mul_one_div]
      apply div_le_div_of_nonneg_right _ hpow.le
      nlinarith [sq_nonneg ((L : ℝ) + 1)]
    exact le_trans hmain hfin

end E142L

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R10_H1_R2_H1_R2.H2 :=
  E142L.log_cube_increment
