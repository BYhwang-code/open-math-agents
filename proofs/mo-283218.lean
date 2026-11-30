import OMAStatements.S_mo_283218
import Mathlib

open OMA.S_mo_283218

namespace MO283218

lemma mass_cons {r n : ℕ} (p : Fin r → ℝ) (a : Fin r) (w : Fin n → Fin r) :
    mass p (Fin.cons a w : Fin (n + 1) → Fin r) = p a * mass p w := by
  simp [mass, Fin.prod_univ_succ]

lemma fluct_cons {r n : ℕ} (p : Fin r → ℝ) (a : Fin r) (w : Fin n → Fin r) :
    fluctuation p (Fin.cons a w : Fin (n + 1) → Fin r) =
      (information (p a) - entropy p) + fluctuation p w := by
  simp [fluctuation, Fin.sum_univ_succ]
  ring

lemma sum_cons {r n : ℕ} (F : (Fin (n + 1) → Fin r) → ℝ) :
    ∑ w, F w = ∑ a, ∑ w : Fin n → Fin r, F (Fin.cons a w) := by
  rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => Fin r)).sum_comp, Fintype.sum_prod_type]
  rfl

lemma mean_zero {r : ℕ} (p : Fin r → ℝ) (hsum : (∑ a, p a) = 1) :
    ∑ a, p a * (information (p a) - entropy p) = 0 := by
  have h : ∑ a, p a * (information (p a) - entropy p) =
      (∑ a, p a * information (p a)) - (∑ a, p a) * entropy p := by
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun a _ => by ring)
  rw [h, hsum]
  simp [entropy]

lemma moments {r : ℕ} (p : Fin r → ℝ) (hsum : (∑ a, p a) = 1) (n : ℕ) :
    (∑ w : Fin n → Fin r, mass p w) = 1 ∧
    (∑ w : Fin n → Fin r, mass p w * fluctuation p w) = 0 ∧
    (∑ w : Fin n → Fin r, mass p w * fluctuation p w ^ 2) =
      (n : ℝ) * ∑ a, p a * (information (p a) - entropy p) ^ 2 := by
  induction n with
  | zero => simp [mass, fluctuation]
  | succ n ih =>
    obtain ⟨h0, h1, h2⟩ := ih
    have hmean := mean_zero p hsum
    refine ⟨?_, ?_, ?_⟩
    · rw [sum_cons]
      simp only [mass_cons]
      simp_rw [← Finset.mul_sum, h0]
      simpa using hsum
    · rw [sum_cons]
      simp only [mass_cons, fluct_cons]
      have key : ∀ a, ∑ w : Fin n → Fin r,
          p a * mass p w * ((information (p a) - entropy p) + fluctuation p w) =
          p a * (information (p a) - entropy p) * (∑ w : Fin n → Fin r, mass p w) +
          p a * (∑ w : Fin n → Fin r, mass p w * fluctuation p w) := by
        intro a
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl (fun w _ => by ring)
      simp_rw [key, h0, h1]
      simpa using hmean
    · rw [sum_cons]
      simp only [mass_cons, fluct_cons]
      have key : ∀ a, ∑ w : Fin n → Fin r,
          p a * mass p w * ((information (p a) - entropy p) + fluctuation p w) ^ 2 =
          p a * (information (p a) - entropy p) ^ 2 * (∑ w : Fin n → Fin r, mass p w) +
          2 * (p a * (information (p a) - entropy p)) *
            (∑ w : Fin n → Fin r, mass p w * fluctuation p w) +
          p a * (∑ w : Fin n → Fin r, mass p w * fluctuation p w ^ 2) := by
        intro a
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
          ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl (fun w _ => by ring)
      simp_rw [key, h0, h1, h2]
      simp only [mul_one, mul_zero, add_zero]
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, hsum]
      push_cast
      ring

lemma fluct_eq {r n : ℕ} (p : Fin r → ℝ) (w : Fin n → Fin r)
    (hne : ∀ i, p (w i) ≠ 0) :
    fluctuation p w = -Real.logb 2 (mass p w) - (n : ℝ) * entropy p := by
  have hlog : Real.logb 2 (mass p w) = ∑ i, Real.logb 2 (p (w i)) := by
    unfold mass
    exact Real.logb_prod _ _ (fun i _ => hne i)
  rw [hlog]
  simp [fluctuation, information, Finset.sum_sub_distrib]

lemma pointwise {r n : ℕ} (p : Fin r → ℝ) (hp : ∀ a, 0 ≤ p a) (hn : 0 < n)
    (ε : ℝ) (hε : 0 < ε) (w : Fin n → Fin r) :
    (if mass p w < (2 : ℝ) ^ (-(n : ℝ) * (entropy p + ε)) ∨
        (2 : ℝ) ^ (-(n : ℝ) * (entropy p - ε)) < mass p w then mass p w else 0) ≤
      mass p w * fluctuation p w ^ 2 / ((n : ℝ) * ε) ^ 2 := by
  have hm0 : 0 ≤ mass p w := Finset.prod_nonneg (fun i _ => hp (w i))
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hnε : 0 < (n : ℝ) * ε := mul_pos hnpos hε
  split_ifs with h
  · rcases hm0.eq_or_lt with h0 | hpos
    · rw [← h0]; simp
    · have hne : ∀ i, p (w i) ≠ 0 := fun i hi =>
        hpos.ne' (Finset.prod_eq_zero (Finset.mem_univ i) hi)
      have hfl := fluct_eq p w hne
      have hsq : ((n : ℝ) * ε) ^ 2 ≤ fluctuation p w ^ 2 := by
        rcases h with h | h
        · have := (Real.logb_lt_iff_lt_rpow (by norm_num : (1 : ℝ) < 2) hpos).2 h
          nlinarith
        · have := (Real.lt_logb_iff_rpow_lt (by norm_num : (1 : ℝ) < 2) hpos).2 h
          nlinarith
      rw [le_div_iff₀ (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left hsq hm0]
  · exact div_nonneg (mul_nonneg hm0 (sq_nonneg _)) (sq_nonneg _)

end MO283218

theorem OMA.solution : type_of% @OMA.S_mo_283218.main := by
  intro r p hp hsum n hn ε hε
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨-, -, h2⟩ := MO283218.moments p hsum n
  calc (∑ w : Fin n → Fin r, if mass p w < (2 : ℝ) ^ (-(n : ℝ) * (entropy p + ε)) ∨
          (2 : ℝ) ^ (-(n : ℝ) * (entropy p - ε)) < mass p w then mass p w else 0)
      ≤ ∑ w : Fin n → Fin r, mass p w * fluctuation p w ^ 2 / ((n : ℝ) * ε) ^ 2 :=
        Finset.sum_le_sum (fun w _ => MO283218.pointwise p hp hn ε hε w)
    _ = (∑ a, p a * (information (p a) - entropy p) ^ 2) / ((n : ℝ) * ε ^ 2) := by
        rw [← Finset.sum_div, h2]
        field_simp
