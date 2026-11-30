import OMAStatements.S_oeis_a288209
import Mathlib

namespace OMA.A288209Sol

open OMA.S_oeis_a288209

theorem P_strictMono : StrictMono (Nat.nth Nat.Prime) :=
  Nat.nth_strictMono Nat.infinite_setOfPred_prime

theorem P_prime (n : ℕ) : (Nat.nth Nat.Prime n).Prime :=
  Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime n

theorem P_ge (n : ℕ) : n + 2 ≤ Nat.nth Nat.Prime n := by
  exact Nat.add_two_le_nth_prime n

theorem P_odd {n : ℕ} (hn : 1 ≤ n) : Odd (Nat.nth Nat.Prime n) := by
  apply (P_prime n).odd_of_ne_two
  have := P_ge n
  omega

theorem key (p c b : ℕ) (hq : Odd (p + c)) (hr : Odd (p + c + b))
    (hlt : (c + b) * b < p + c + b) : ¬ Odd ((p * (p + c)) % (p + c + b)) := by
  have h1 : (p * (p + c)) % (p + c + b) = (c + b) * b := by
    have h2 : p * (p + c) + (p + c + b) * (c + b + b)
        = (c + b) * b + (p + c + b) * (p + c + b) := by ring
    have h3 : (p * (p + c) + (p + c + b) * (c + b + b)) % (p + c + b)
        = (p * (p + c)) % (p + c + b) := Nat.add_mul_mod_self_left _ _ _
    have h4 : ((c + b) * b + (p + c + b) * (p + c + b)) % (p + c + b)
        = ((c + b) * b) % (p + c + b) := Nat.add_mul_mod_self_left _ _ _
    rw [← h3, h2, h4, Nat.mod_eq_of_lt hlt]
  rw [h1, Nat.not_odd_iff_even]
  have hb : Even b := by
    rcases hq with ⟨x, hx⟩
    rcases hr with ⟨y, hy⟩
    exact ⟨y - x, by omega⟩
  exact hb.mul_left _

theorem real_bound (C L c b r : ℝ) (hC : 0 < C) (hc0 : 0 ≤ c) (hb0 : 0 ≤ b) (hr : 0 < r)
    (hc : c ≤ C * L ^ 2) (hb : b ≤ C * L ^ 2)
    (hL : L ^ 4 ≤ 1 / (4 * C ^ 2) * r) : (c + b) * b < r := by
  have hCL : 0 ≤ C * L ^ 2 := by positivity
  have h1 : (c + b) * b ≤ (C * L ^ 2 + C * L ^ 2) * (C * L ^ 2) :=
    mul_le_mul (add_le_add hc hb) hb hb0 (by linarith)
  have h2 : (C * L ^ 2 + C * L ^ 2) * (C * L ^ 2) = 2 * C ^ 2 * L ^ 4 := by ring
  have h3 : 2 * C ^ 2 * L ^ 4 ≤ 2 * C ^ 2 * (1 / (4 * C ^ 2) * r) :=
    mul_le_mul_of_nonneg_left hL (by positivity)
  have h4 : 2 * C ^ 2 * (1 / (4 * C ^ 2) * r) = r / 2 := by
    field_simp
    ring
  linarith

end OMA.A288209Sol

open OMA.S_oeis_a288209 OMA.A288209Sol in
theorem OMA.solution : type_of% @OMA.S_oeis_a288209.main := by
  intro h
  unfold CramerConjecture at h
  obtain ⟨C, hCpos, hC⟩ := h.exists_pos
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hC.bound
  have hlo := (Real.isLittleO_pow_log_id_atTop (n := 4)).def
    (c := 1 / (4 * C ^ 2)) (by positivity)
  obtain ⟨X, hX⟩ := Filter.eventually_atTop.1 hlo
  refine (Set.finite_le_nat (max (max N 2) (⌈X⌉₊))).subset ?_
  rintro k ⟨_, hodd⟩
  by_contra hk
  have hk' : max (max N 2) (⌈X⌉₊) < k := not_le.1 hk
  simp only [max_lt_iff] at hk'
  obtain ⟨⟨hkN, hk2⟩, hkX⟩ := hk'
  clear hk
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  have e1 : prime (m + 2) = Nat.nth Nat.Prime (m + 1) := rfl
  have e2 : prime (m + 2 + 1) = Nat.nth Nat.Prime (m + 2) := rfl
  have e3 : prime (m + 2 + 2) = Nat.nth Nat.Prime (m + 3) := rfl
  have e2' : prime (m + 2 + 1 + 1) = Nat.nth Nat.Prime (m + 3) := rfl
  have hA := hN (m + 2) hkN.le
  have hB := hN (m + 2 + 1) (by omega)
  rw [e2, e1] at hA
  rw [e2', e2] at hB
  rw [e1, e2, e3] at hodd
  have hpq : Nat.nth Nat.Prime (m + 1) < Nat.nth Nat.Prime (m + 2) :=
    P_strictMono (by omega)
  have hqr : Nat.nth Nat.Prime (m + 2) < Nat.nth Nat.Prime (m + 3) :=
    P_strictMono (by omega)
  have hp2 := P_ge (m + 1)
  have hr2 := P_ge (m + 3)
  have hoq : Odd (Nat.nth Nat.Prime (m + 2)) := P_odd (by omega)
  have hor : Odd (Nat.nth Nat.Prime (m + 3)) := P_odd (by omega)
  generalize Nat.nth Nat.Prime (m + 1) = p at *
  generalize Nat.nth Nat.Prime (m + 3) = r at *
  generalize Nat.nth Nat.Prime (m + 2) = q at *
  obtain ⟨c, rfl⟩ : ∃ c, q = p + c := ⟨q - p, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b, r = p + c + b := ⟨r - (p + c), by omega⟩
  refine key p c b hoq hor ?_ hodd
  have hpR : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 2 ≤ p)
  have hlogp : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by linarith)
  have hlogpq : Real.log (p : ℝ) ≤ Real.log ((p + c : ℕ) : ℝ) :=
    Real.log_le_log (by linarith) (by exact_mod_cast (by omega : p ≤ p + c))
  have hlogqr : Real.log ((p + c : ℕ) : ℝ) ≤ Real.log ((p + c + b : ℕ) : ℝ) :=
    Real.log_le_log (by exact_mod_cast (by omega : 0 < p + c))
      (by exact_mod_cast (by omega : p + c ≤ p + c + b))
  have hXr : X ≤ ((p + c + b : ℕ) : ℝ) := by
    have h1 : X ≤ (⌈X⌉₊ : ℝ) := Nat.le_ceil X
    have h2 : ((⌈X⌉₊ : ℕ) : ℝ) ≤ ((p + c + b : ℕ) : ℝ) := by
      exact_mod_cast (by omega : ⌈X⌉₊ ≤ p + c + b)
    linarith
  have hL := hX _ hXr
  rw [Real.norm_eq_abs, Real.norm_eq_abs, id, abs_of_nonneg (by positivity),
    abs_of_nonneg (by positivity)] at hL
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (sq_nonneg (Real.log (p : ℝ)))] at hA
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (sq_nonneg (Real.log ((p + c : ℕ) : ℝ)))] at hB
  have hc : (c : ℝ) ≤ C * Real.log ((p + c + b : ℕ) : ℝ) ^ 2 := by
    have h1 : (c : ℝ) = ((p + c : ℕ) : ℝ) - (p : ℝ) := by push_cast; ring
    have h2 : |((p + c : ℕ) : ℝ) - (p : ℝ)| = (c : ℝ) := by
      rw [← h1]; exact abs_of_nonneg (by positivity)
    rw [h2] at hA
    have h3 : Real.log (p : ℝ) ^ 2 ≤ Real.log ((p + c + b : ℕ) : ℝ) ^ 2 :=
      pow_le_pow_left₀ hlogp (by linarith) 2
    nlinarith
  have hb : (b : ℝ) ≤ C * Real.log ((p + c + b : ℕ) : ℝ) ^ 2 := by
    have h1 : (b : ℝ) = ((p + c + b : ℕ) : ℝ) - ((p + c : ℕ) : ℝ) := by push_cast; ring
    have h2 : |((p + c + b : ℕ) : ℝ) - ((p + c : ℕ) : ℝ)| = (b : ℝ) := by
      rw [← h1]; exact abs_of_nonneg (by positivity)
    rw [h2] at hB
    have h3 : Real.log ((p + c : ℕ) : ℝ) ^ 2 ≤ Real.log ((p + c + b : ℕ) : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by linarith) hlogqr 2
    nlinarith
  have hfin := real_bound C (Real.log ((p + c + b : ℕ) : ℝ)) (c : ℝ) (b : ℝ)
    ((p + c + b : ℕ) : ℝ) hCpos (by positivity) (by positivity)
    (by exact_mod_cast (by omega : 0 < p + c + b)) hc hb hL
  exact_mod_cast hfin
