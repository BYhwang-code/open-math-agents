import OMAStatements.S_mo_186259
import Mathlib

namespace MO186259

open OMA.S_mo_186259

lemma jump_nonneg (a b s : ℝ) (h : 0 ≤ s) : jump a b s = a * s := by
  unfold jump
  rw [max_eq_left h, max_eq_right (by linarith)]
  ring

lemma jump_nonpos (a b s : ℝ) (h : s ≤ 0) : jump a b s = b * s := by
  unfold jump
  rw [max_eq_right h, max_eq_left (by linarith)]
  ring

lemma jump_diag (t s : ℝ) : jump t t s = t * s := by
  rcases le_total 0 s with h | h
  · exact jump_nonneg t t s h
  · exact jump_nonpos t t s h

lemma mv0 (x : Fin 2 → ℝ) : dirichlet.mulVec x 0 = 2 * x 0 - x 1 := by
  simp [dirichlet, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  ring

lemma mv1 (x : Fin 2 → ℝ) : dirichlet.mulVec x 1 = -x 0 + 2 * x 1 := by
  simp [dirichlet, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

lemma eq_zero_of (x : Fin 2 → ℝ) (h0 : x 0 = 0) (h1 : x 1 = 0) : x = 0 := by
  funext i
  fin_cases i
  · simpa using h0
  · simpa using h1

lemma part1 (n : ℕ) (M : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    Resonant M t t ↔ ∃ x : Fin n → ℝ, x ≠ 0 ∧ M.mulVec x = t • x := by
  constructor
  · rintro ⟨x, hx, h⟩
    refine ⟨x, hx, ?_⟩
    funext i
    rw [h i, jump_diag]
    simp
  · rintro ⟨x, hx, h⟩
    refine ⟨x, hx, ?_⟩
    intro i
    rw [h, jump_diag]
    simp

lemma part2_mp (a b : ℝ) (hR : Resonant dirichlet a b) :
    a = 1 ∨ b = 1 ∨ (2 < a ∧ (a - 2) * (b - 2) = 1) := by
  obtain ⟨x, hx, h⟩ := hR
  have h0 := h 0
  have h1 := h 1
  rw [mv0] at h0
  rw [mv1] at h1
  rcases le_total 0 (x 0) with p0 | p0 <;> rcases le_total 0 (x 1) with p1 | p1
  · -- both nonnegative
    rw [jump_nonneg a b _ p0] at h0
    rw [jump_nonneg a b _ p1] at h1
    left
    by_contra ha
    have hs : (a - 1) * (x 0 + x 1) = 0 := by linarith
    have hs' : x 0 + x 1 = 0 := by
      rcases mul_eq_zero.mp hs with h' | h'
      · exact absurd (by linarith) ha
      · exact h'
    exact hx (eq_zero_of x (by linarith) (by linarith))
  · -- x0 nonnegative, x1 nonpositive
    rw [jump_nonneg a b _ p0] at h0
    rw [jump_nonpos a b _ p1] at h1
    have q0 : 0 < x 0 := by
      rcases p0.lt_or_eq with q | q
      · exact q
      · exfalso
        have e0 : x 0 = 0 := q.symm
        rw [e0] at h0
        exact hx (eq_zero_of x e0 (by linarith))
    have q1 : x 1 < 0 := by
      rcases p1.lt_or_eq with q | q
      · exact q
      · exfalso
        rw [q] at h1
        linarith
    have e1 : (2 - a) * x 0 = x 1 := by linarith
    have e2 : (2 - b) * x 1 = x 0 := by linarith
    have ha : 2 < a := by
      by_contra hc
      have : 0 ≤ (2 - a) * x 0 := mul_nonneg (by linarith) p0
      linarith
    right; right
    refine ⟨ha, ?_⟩
    have e3 : ((a - 2) * (b - 2) - 1) * x 0 = 0 := by
      have : (2 - b) * ((2 - a) * x 0) = x 0 := by rw [e1]; exact e2
      linarith
    rcases mul_eq_zero.mp e3 with h' | h'
    · linarith
    · exact absurd h' (ne_of_gt q0)
  · -- x0 nonpositive, x1 nonnegative
    rw [jump_nonpos a b _ p0] at h0
    rw [jump_nonneg a b _ p1] at h1
    have q1 : 0 < x 1 := by
      rcases p1.lt_or_eq with q | q
      · exact q
      · exfalso
        have e1 : x 1 = 0 := q.symm
        rw [e1] at h1
        exact hx (eq_zero_of x (by linarith) e1)
    have q0 : x 0 < 0 := by
      rcases p0.lt_or_eq with q | q
      · exact q
      · exfalso
        rw [q] at h0
        linarith
    have e1 : (2 - a) * x 1 = x 0 := by linarith
    have e2 : (2 - b) * x 0 = x 1 := by linarith
    have ha : 2 < a := by
      by_contra hc
      have : 0 ≤ (2 - a) * x 1 := mul_nonneg (by linarith) p1
      linarith
    right; right
    refine ⟨ha, ?_⟩
    have e3 : ((a - 2) * (b - 2) - 1) * x 1 = 0 := by
      have : (2 - b) * ((2 - a) * x 1) = x 1 := by rw [e1]; exact e2
      linarith
    rcases mul_eq_zero.mp e3 with h' | h'
    · linarith
    · exact absurd h' (ne_of_gt q1)
  · -- both nonpositive
    rw [jump_nonpos a b _ p0] at h0
    rw [jump_nonpos a b _ p1] at h1
    right; left
    by_contra hb
    have hs : (b - 1) * (x 0 + x 1) = 0 := by linarith
    have hs' : x 0 + x 1 = 0 := by
      rcases mul_eq_zero.mp hs with h' | h'
      · exact absurd (by linarith) hb
      · exact h'
    exact hx (eq_zero_of x (by linarith) (by linarith))

lemma part2_mpr (a b : ℝ) (hc : a = 1 ∨ b = 1 ∨ (2 < a ∧ (a - 2) * (b - 2) = 1)) :
    Resonant dirichlet a b := by
  rcases hc with ha | hb | ⟨ha, hab⟩
  · refine ⟨![1, 1], ?_, ?_⟩
    · intro h
      have := congrFun h 0
      simp at this
    · intro i
      fin_cases i
      · show dirichlet.mulVec ![1, 1] 0 = jump a b (![1, 1] 0)
        rw [mv0, jump_nonneg a b _ (by simp)]
        simp [ha]
        norm_num
      · show dirichlet.mulVec ![1, 1] 1 = jump a b (![1, 1] 1)
        rw [mv1, jump_nonneg a b _ (by simp)]
        simp [ha]
        norm_num
  · refine ⟨![-1, -1], ?_, ?_⟩
    · intro h
      have := congrFun h 0
      simp at this
    · intro i
      fin_cases i
      · show dirichlet.mulVec ![-1, -1] 0 = jump a b (![-1, -1] 0)
        rw [mv0, jump_nonpos a b _ (by simp)]
        simp [hb]
        norm_num
      · show dirichlet.mulVec ![-1, -1] 1 = jump a b (![-1, -1] 1)
        rw [mv1, jump_nonpos a b _ (by simp)]
        simp [hb]
        norm_num
  · refine ⟨![1, 2 - a], ?_, ?_⟩
    · intro h
      have := congrFun h 0
      simp at this
    · intro i
      fin_cases i
      · show dirichlet.mulVec ![1, 2 - a] 0 = jump a b (![1, 2 - a] 0)
        rw [mv0, jump_nonneg a b _ (by simp)]
        simp
      · show dirichlet.mulVec ![1, 2 - a] 1 = jump a b (![1, 2 - a] 1)
        rw [mv1, jump_nonpos a b _ (by simp; linarith)]
        simp
        linarith

end MO186259

theorem OMA.solution : type_of% @OMA.S_mo_186259.main :=
  ⟨MO186259.part1, fun a b => ⟨MO186259.part2_mp a b, MO186259.part2_mpr a b⟩⟩
