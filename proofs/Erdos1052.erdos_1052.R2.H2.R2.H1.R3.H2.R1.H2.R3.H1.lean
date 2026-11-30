import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H2_R1_H2_R3
import Mathlib

lemma stepC : ∀ p e : ℕ, (p % 3 = 2 ∧ Odd e → 3 ∣ 1 + p ^ e) ∧ ((p % 3 = 1 ∨ (p % 3 = 2 ∧ Even e)) → ¬ 3 ∣ 1 + p ^ e) := by
  intro p e
  have hsq : ∀ k : ℕ, p % 3 = 2 → (p * p) ^ k % 3 = 1 := by
    intro k h
    have h1 : p * p % 3 = 1 := by simp [Nat.mul_mod, h]
    rw [Nat.pow_mod, h1]; simp
  constructor
  · rintro ⟨h2, k, rfl⟩
    have e1 : p ^ (2 * k + 1) = (p * p) ^ k * p := by rw [pow_succ, pow_mul, sq]
    have : p ^ (2 * k + 1) % 3 = 2 := by rw [e1, Nat.mul_mod, hsq k h2, h2]
    omega
  · rintro (h1 | ⟨h2, k, rfl⟩)
    · have : p ^ e % 3 = 1 := by rw [Nat.pow_mod, h1]; simp
      omega
    · have e1 : p ^ (k + k) = (p * p) ^ k := by rw [← two_mul, pow_mul, sq]
      have : p ^ (k + k) % 3 = 1 := by rw [e1]; exact hsq k h2
      omega

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H2_R1_H2_R3.H1 := stepC
