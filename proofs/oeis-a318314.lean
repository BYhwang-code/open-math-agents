import OMAStatements.S_oeis_a318314
import Mathlib

namespace A318314P
open Finset
open OMA.S_oeis_a318314

/-- c k = centralBinom k / 4^k -/
noncomputable def c (k : ℕ) : ℚ := (Nat.centralBinom k : ℚ) / 4 ^ k

lemma c_zero : c 0 = 1 := by simp [c]

lemma c_succ (k : ℕ) : ((k : ℚ) + 1) * c (k + 1) = ((k : ℚ) + 1 / 2) * c k := by
  have h := Nat.succ_mul_centralBinom_succ k
  have h' : ((k : ℚ) + 1) * (Nat.centralBinom (k + 1) : ℚ) = 2 * (2 * k + 1) * Nat.centralBinom k := by
    exact_mod_cast h
  unfold c
  rw [pow_succ]
  field_simp
  linarith

/-- antidiagonal form of the convolution -/
lemma conv_anti (n : ℕ) : ∑ ij ∈ antidiagonal n, c ij.1 * c ij.2 = 1 := by
  induction n with
  | zero => simp [c_zero]
  | succ n ih =>
    have h1 : ∑ ij ∈ antidiagonal (n + 1), (ij.1 : ℚ) * (c ij.1 * c ij.2)
        = ∑ ij ∈ antidiagonal n, ((ij.1 : ℚ) + 1 / 2) * (c ij.1 * c ij.2) := by
      rw [Finset.Nat.sum_antidiagonal_succ]
      simp only [Nat.cast_zero, zero_mul, zero_add]
      refine Finset.sum_congr rfl fun ij _ => ?_
      have := c_succ ij.1
      push_cast
      rw [← mul_assoc, this, mul_assoc]
    have h2 : ∑ ij ∈ antidiagonal (n + 1), (ij.2 : ℚ) * (c ij.1 * c ij.2)
        = ∑ ij ∈ antidiagonal n, ((ij.2 : ℚ) + 1 / 2) * (c ij.1 * c ij.2) := by
      rw [Finset.Nat.sum_antidiagonal_succ']
      simp only [Nat.cast_zero, zero_mul, zero_add]
      refine Finset.sum_congr rfl fun ij _ => ?_
      have := c_succ ij.2
      push_cast
      rw [mul_left_comm, this]
      ring
    have h3 : ∑ ij ∈ antidiagonal (n + 1), ((n : ℚ) + 1) * (c ij.1 * c ij.2)
        = ∑ ij ∈ antidiagonal n, ((n : ℚ) + 1) * (c ij.1 * c ij.2) := by
      have e1 : ∑ ij ∈ antidiagonal (n + 1), ((n : ℚ) + 1) * (c ij.1 * c ij.2)
          = ∑ ij ∈ antidiagonal (n + 1), ((ij.1 : ℚ) * (c ij.1 * c ij.2)
            + (ij.2 : ℚ) * (c ij.1 * c ij.2)) := by
        refine Finset.sum_congr rfl fun ij hij => ?_
        have : ij.1 + ij.2 = n + 1 := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
        have : (ij.1 : ℚ) + ij.2 = n + 1 := by exact_mod_cast this
        rw [← this]; ring
      rw [e1, Finset.sum_add_distrib, h1, h2, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ij hij => ?_
      have : ij.1 + ij.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
      have : (ij.1 : ℚ) + ij.2 = n := by exact_mod_cast this
      rw [← this]; ring
    rw [← Finset.mul_sum, ← Finset.mul_sum, ih] at h3
    have hn : ((n : ℚ) + 1) ≠ 0 := by positivity
    exact mul_left_cancel₀ hn h3

lemma conv1 (n : ℕ) : ∑ k ∈ range (n + 1), c k * c (n - k) = 1 := by
  rw [← conv_anti n, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => c i * c j)]

lemma sum_range_two_mul (F : ℕ → ℚ) (m : ℕ) :
    ∑ k ∈ range (2 * m), F k = ∑ s ∈ range m, (F (2 * s) + F (2 * s + 1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ]
    ring

lemma conv2 (e : ℕ) (he : 0 < e) : ∑ k ∈ range (e + 1), c (k / 2) * c ((e - k) / 2) = 2 := by
  rcases Nat.even_or_odd' e with ⟨m, rfl | rfl⟩
  · have hm : 0 < m := by omega
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    rw [Finset.sum_range_succ, sum_range_two_mul, Finset.sum_add_distrib]
    have e1 : ∑ s ∈ range (m + 1), c (2 * s / 2) * c ((2 * (m + 1) - 2 * s) / 2)
        + c (2 * (m + 1) / 2) * c ((2 * (m + 1) - 2 * (m + 1)) / 2) = 1 := by
      rw [← conv1 (m + 1), Finset.sum_range_succ _ (m + 1)]
      congr 1
      · refine Finset.sum_congr rfl fun s hs => ?_
        have : s < m + 1 := Finset.mem_range.mp hs
        rw [show 2 * s / 2 = s by omega, show (2 * (m + 1) - 2 * s) / 2 = m + 1 - s by omega]
      · rw [show 2 * (m + 1) / 2 = m + 1 by omega, show (2 * (m + 1) - 2 * (m + 1)) / 2 = m + 1 - (m + 1) by omega]
    have e2 : ∑ s ∈ range (m + 1), c ((2 * s + 1) / 2) * c ((2 * (m + 1) - (2 * s + 1)) / 2) = 1 := by
      rw [← conv1 m]
      refine Finset.sum_congr rfl fun s hs => ?_
      have : s < m + 1 := Finset.mem_range.mp hs
      rw [show (2 * s + 1) / 2 = s by omega, show (2 * (m + 1) - (2 * s + 1)) / 2 = m - s by omega]
    linarith
  · rw [show 2 * m + 1 + 1 = 2 * (m + 1) by ring, sum_range_two_mul, Finset.sum_add_distrib]
    have e1 : ∑ s ∈ range (m + 1), c (2 * s / 2) * c ((2 * m + 1 - 2 * s) / 2) = 1 := by
      rw [← conv1 m]
      refine Finset.sum_congr rfl fun s hs => ?_
      have : s < m + 1 := Finset.mem_range.mp hs
      rw [show 2 * s / 2 = s by omega, show (2 * m + 1 - 2 * s) / 2 = m - s by omega]
    have e2 : ∑ s ∈ range (m + 1), c ((2 * s + 1) / 2) * c ((2 * m + 1 - (2 * s + 1)) / 2) = 1 := by
      rw [← conv1 m]
      refine Finset.sum_congr rfl fun s hs => ?_
      have : s < m + 1 := Finset.mem_range.mp hs
      rw [show (2 * s + 1) / 2 = s by omega, show (2 * m + 1 - (2 * s + 1)) / 2 = m - s by omega]
    rw [e1, e2]; norm_num


/-- binary digit sum -/
def s2 (k : ℕ) : ℕ := (Nat.digits 2 k).sum

lemma s2_le (k : ℕ) : s2 k ≤ k := Nat.digit_sum_le 2 k

lemma s2_rec (k : ℕ) : s2 k = k % 2 + s2 (k / 2) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [s2]
  · unfold s2
    rw [Nat.digits_def' (by norm_num) hk, List.sum_cons]

lemma s2_two_mul (k : ℕ) : s2 (2 * k) = s2 k := by
  rw [s2_rec (2 * k)]
  rw [show 2 * k % 2 = 0 by omega, show 2 * k / 2 = k by omega, zero_add]

lemma padic_centralBinom (k : ℕ) : padicValNat 2 (Nat.centralBinom k) = s2 k := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h := @sub_one_mul_padicValNat_choose_eq_sub_sum_digits' 2 k k _
  rw [Nat.centralBinom_eq_two_mul_choose, two_mul]
  have h2 : (Nat.digits 2 (k + k)).sum = s2 k := by
    rw [← two_mul]; exact s2_two_mul k
  rw [h2] at h
  change (2 - 1) * _ = s2 k + s2 k - s2 k at h
  omega

/-- q = (odd) / 2^t -/
def P (q : ℚ) (t : ℕ) : Prop := ∃ m : ℕ, Odd m ∧ q = (m : ℚ) / 2 ^ t

lemma P_one : P 1 0 := ⟨1, odd_one, by simp⟩

lemma P_mul {q1 q2 : ℚ} {t1 t2 : ℕ} (h1 : P q1 t1) (h2 : P q2 t2) : P (q1 * q2) (t1 + t2) := by
  obtain ⟨m1, ho1, rfl⟩ := h1
  obtain ⟨m2, ho2, rfl⟩ := h2
  refine ⟨m1 * m2, ho1.mul ho2, ?_⟩
  push_cast
  rw [pow_add]
  field_simp

lemma P_prod {ι : Type*} (S : Finset ι) (q : ι → ℚ) (t : ι → ℕ) (h : ∀ i ∈ S, P (q i) (t i)) :
    P (∏ i ∈ S, q i) (∑ i ∈ S, t i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using P_one
  | insert a S ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact P_mul (h a (Finset.mem_insert_self a S))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma P_den {q : ℚ} {t : ℕ} (h : P q t) : q.den = 2 ^ t := by
  obtain ⟨m, ho, rfl⟩ := h
  have hc : Nat.Coprime (m : ℤ).natAbs ((2 : ℤ) ^ t).natAbs := by
    rw [Int.natAbs_natCast, Int.natAbs_pow]
    apply Nat.Coprime.pow_right
    rw [Nat.coprime_comm]
    exact (Nat.coprime_two_left (n := m)).mpr ho
  have h := Rat.den_div_eq_of_coprime (a := (m : ℤ)) (b := (2 : ℤ) ^ t) (by positivity) hc
  push_cast at h
  exact_mod_cast h

lemma P_c (k : ℕ) : P (c k) (2 * k - s2 k) := by
  obtain ⟨j, m, hm, hjm⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.centralBinom_ne_zero k)
  have hj : j = s2 k := by
    rw [← padic_centralBinom k, hjm]
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    rw [padicValNat.mul (by positivity) (by rintro rfl; simp at hm), padicValNat.prime_pow,
      padicValNat.eq_zero_of_not_dvd (by rw [Nat.two_dvd_ne_zero]; exact Nat.odd_iff.mp hm), add_zero]
  refine ⟨m, hm, ?_⟩
  unfold c
  rw [hjm, hj]
  have hle : s2 k ≤ 2 * k := by have := s2_le k; omega
  have : (4 : ℚ) ^ k = 2 ^ (s2 k) * 2 ^ (2 * k - s2 k) := by
    rw [← pow_add, Nat.add_sub_cancel' hle, pow_mul]; norm_num
  rw [this]
  push_cast
  field_simp


/-- prime power values of the candidate -/
noncomputable def G (p e : ℕ) : ℚ := if p = 2 then c e else c (e / 2)

lemma G_zero (p : ℕ) : G p 0 = 1 := by
  unfold G; split_ifs <;> simp [c_zero]

noncomputable def gfun (n : ℕ) : ℚ :=
  if n = 0 then 0 else ∏ p ∈ n.primeFactors, G p (n.factorization p)

noncomputable def gA : ArithmeticFunction ℚ := ⟨gfun, by simp [gfun]⟩

lemma gA_apply (n : ℕ) (hn : n ≠ 0) : gA n = ∏ p ∈ n.primeFactors, G p (n.factorization p) := by
  change gfun n = _
  simp [gfun, hn]

lemma gA_one : gA 1 = 1 := by
  rw [gA_apply 1 one_ne_zero]; simp

lemma gA_mult : gA.IsMultiplicative := by
  rw [ArithmeticFunction.IsMultiplicative.iff_ne_zero]
  refine ⟨gA_one, ?_⟩
  intro m n hm hn hmn
  rw [gA_apply _ (mul_ne_zero hm hn), gA_apply _ hm, gA_apply _ hn, hmn.primeFactors_mul,
    Finset.prod_union hmn.disjoint_primeFactors]
  congr 1
  · refine Finset.prod_congr rfl fun p hp => ?_
    have hpm := Nat.dvd_of_mem_primeFactors hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have : ¬ p ∣ n := fun hpn => hpp.one_lt.ne' (Nat.eq_one_of_dvd_coprimes hmn hpm hpn)
    rw [Nat.factorization_mul hm hn, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd this, add_zero]
  · refine Finset.prod_congr rfl fun p hp => ?_
    have hpn := Nat.dvd_of_mem_primeFactors hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have : ¬ p ∣ m := fun hpm => hpp.one_lt.ne' (Nat.eq_one_of_dvd_coprimes hmn hpm hpn)
    rw [Nat.factorization_mul hm hn, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd this, zero_add]

lemma gA_prime_pow {p : ℕ} (hp : p.Prime) (i : ℕ) : gA (p ^ i) = G p i := by
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · rw [pow_zero, gA_one, G_zero]
  · rw [gA_apply _ (pow_ne_zero _ hp.ne_zero), Nat.primeFactors_prime_pow hi.ne' hp,
      Finset.prod_singleton, Nat.factorization_pow_self hp]

noncomputable def AA : ArithmeticFunction ℚ := ⟨fun n => (A068068 n : ℚ), by simp [A068068]⟩

lemma AA_apply (n : ℕ) : AA n = (A068068 n : ℚ) := rfl

lemma A_mul {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) (h : Nat.Coprime m n) :
    A068068 (m * n) = A068068 m * A068068 n := by
  unfold A068068
  rw [← Finset.card_product]
  symm
  refine Finset.card_nbij' (fun x => x.1 * x.2) (fun d => (Nat.gcd d m, Nat.gcd d n)) ?_ ?_ ?_ ?_
  · rintro ⟨a, b⟩ hab
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_filter,
      Nat.mem_divisors] at hab ⊢
    obtain ⟨⟨⟨ham, _⟩, hao, hac⟩, ⟨hbn, _⟩, hbo, hbc⟩ := hab
    refine ⟨⟨mul_dvd_mul ham hbn, mul_ne_zero hm hn⟩, hao.mul hbo, ?_⟩
    rw [Nat.mul_div_mul_comm ham hbn]
    have h1 : Nat.Coprime a (n / b) :=
      Nat.Coprime.coprime_dvd_left ham (Nat.Coprime.coprime_dvd_right (Nat.div_dvd_of_dvd hbn) h)
    have h2 : Nat.Coprime b (m / a) :=
      Nat.Coprime.coprime_dvd_left hbn
        (Nat.Coprime.coprime_dvd_right (Nat.div_dvd_of_dvd ham) h.symm)
    exact Nat.Coprime.mul_left (Nat.Coprime.mul_right hac h1) (Nat.Coprime.mul_right h2 hbc)
  · intro d hd
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_filter,
      Nat.mem_divisors] at hd ⊢
    obtain ⟨⟨hdmn, _⟩, hdo, hdc⟩ := hd
    have hd_eq : Nat.gcd d m * Nat.gcd d n = d := by
      rw [← Nat.Coprime.gcd_mul d h]; exact Nat.gcd_eq_left hdmn
    have hq : m * n / d = m / Nat.gcd d m * (n / Nat.gcd d n) := by
      conv_lhs => rw [← hd_eq]
      exact Nat.mul_div_mul_comm (Nat.gcd_dvd_right d m) (Nat.gcd_dvd_right d n)
    rw [hq] at hdc
    refine ⟨⟨⟨Nat.gcd_dvd_right d m, hm⟩, hdo.of_dvd_nat (Nat.gcd_dvd_left d m), ?_⟩,
      ⟨Nat.gcd_dvd_right d n, hn⟩, hdo.of_dvd_nat (Nat.gcd_dvd_left d n), ?_⟩
    · exact Nat.Coprime.coprime_dvd_left (Nat.gcd_dvd_left d m)
        (Nat.Coprime.coprime_dvd_right (Dvd.intro _ rfl) hdc)
    · exact Nat.Coprime.coprime_dvd_left (Nat.gcd_dvd_left d n)
        (Nat.Coprime.coprime_dvd_right (Dvd.intro_left _ rfl) hdc)
  · rintro ⟨a, b⟩ hab
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_filter,
      Nat.mem_divisors] at hab
    obtain ⟨⟨⟨ham, _⟩, hao, hac⟩, ⟨hbn, _⟩, hbo, hbc⟩ := hab
    have hbm : Nat.Coprime b m := Nat.Coprime.coprime_dvd_left hbn h.symm
    have han : Nat.Coprime a n := Nat.Coprime.coprime_dvd_left ham h
    simp only [Prod.mk.injEq]
    constructor
    · rw [Nat.Coprime.gcd_mul_right_cancel a hbm]; exact Nat.gcd_eq_left ham
    · rw [Nat.Coprime.gcd_mul_left_cancel b han]; exact Nat.gcd_eq_left hbn
  · intro d hd
    simp only [Finset.mem_coe, Finset.mem_filter, Nat.mem_divisors] at hd
    obtain ⟨⟨hdmn, _⟩, hdo, hdc⟩ := hd
    change Nat.gcd d m * Nat.gcd d n = d
    rw [← Nat.Coprime.gcd_mul d h]; exact Nat.gcd_eq_left hdmn

lemma AA_mult : AA.IsMultiplicative := by
  rw [ArithmeticFunction.IsMultiplicative.iff_ne_zero]
  refine ⟨?_, ?_⟩
  · rw [AA_apply]; simp [A068068, Finset.filter_singleton]
  · intro m n hm hn hmn
    rw [AA_apply, AA_apply, AA_apply, A_mul hm hn hmn]; push_cast; rfl

lemma AA_prime_pow {p : ℕ} (hp : p.Prime) (e : ℕ) :
    AA (p ^ e) = if p = 2 ∨ e = 0 then 1 else 2 := by
  rw [AA_apply]
  unfold A068068
  rw [Finset.card_filter]
  push_cast
  rw [Nat.sum_divisors_prime_pow hp]
  have key : ∀ i ∈ range (e + 1),
      (if Odd (p ^ i) ∧ Nat.Coprime (p ^ i) (p ^ e / p ^ i) then (1 : ℚ) else 0)
        = (if i = 0 then 1 else 0) + (if i = e then (if p = 2 ∨ e = 0 then 0 else 1) else 0) := by
    intro i hi
    have hie : i ≤ e := by have := Finset.mem_range.mp hi; omega
    rw [Nat.pow_div hie hp.pos]
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · rcases Nat.eq_zero_or_pos e with rfl | he0
      · simp
      · simp [he0.ne]
    · have hi0' : i ≠ 0 := hi0.ne'
      by_cases hie' : i = e
      · subst hie'
        by_cases hp2 : p = 2
        · subst hp2
          simp [hi0', Nat.odd_pow_iff hi0']
        · have hodd : Odd p := hp.odd_of_ne_two hp2
          simp [hi0', hp2, Nat.odd_pow_iff hi0', hodd]
      · have h1 : ¬ Nat.Coprime (p ^ i) (p ^ (e - i)) := by
          rw [Nat.coprime_pow_left_iff hi0, Nat.coprime_pow_right_iff (by omega)]
          simp [hp.ne_one]
        simp [hi0', hie', h1]
  rw [Finset.sum_congr rfl key, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
  simp only [Finset.mem_range]
  by_cases h : p = 2 ∨ e = 0
  · simp [h]
  · simp [h]; norm_num

lemma gg_eq : gA * gA = AA := by
  rw [ArithmeticFunction.IsMultiplicative.eq_iff_eq_on_prime_powers _ (gA_mult.mul gA_mult) _
    AA_mult]
  intro p e hp
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (fun a b => gA a * gA b),
    Nat.sum_divisors_prime_pow hp, AA_prime_pow hp]
  have key : ∀ i ∈ range (e + 1), gA (p ^ i) * gA (p ^ e / p ^ i) = G p i * G p (e - i) := by
    intro i hi
    have hie : i ≤ e := by have := Finset.mem_range.mp hi; omega
    rw [Nat.pow_div hie hp.pos, gA_prime_pow hp, gA_prime_pow hp]
  rw [Finset.sum_congr rfl key]
  by_cases hp2 : p = 2
  · subst hp2
    simp only [G, if_true, true_or]
    exact conv1 e
  · simp only [G, hp2, if_false, false_or]
    rcases Nat.eq_zero_or_pos e with rfl | he
    · simp [c_zero]
    · rw [if_neg he.ne']
      exact conv2 e he

lemma conv_split (n : ℕ) (hn : 1 < n) (F : ℕ → ℚ) :
    ∑ d ∈ n.divisors, F d
      = F 1 + F n + ∑ d ∈ n.divisors.filter (fun d => 1 < d ∧ d < n), F d := by
  rw [← Finset.sum_filter_add_sum_filter_not n.divisors (fun d => 1 < d ∧ d < n)]
  have hset : n.divisors.filter (fun d => ¬ (1 < d ∧ d < n)) = {1, n} := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hd, hn0⟩, h⟩
      have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hd (by omega)
      have hle : d ≤ n := Nat.le_of_dvd (by omega) hd
      omega
    · rintro (rfl | rfl)
      · exact ⟨⟨one_dvd _, by omega⟩, by omega⟩
      · exact ⟨⟨dvd_rfl, by omega⟩, by omega⟩
  rw [hset, Finset.sum_pair (by omega)]
  ring

lemma f_eq_g : ∀ n : ℕ, 0 < n → f n = gA n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    rcases Nat.lt_or_ge 1 n with h1 | h1
    · rw [f, dif_neg (by omega)]
      rw [Finset.sum_attach (n.divisors.filter fun d => 1 < d ∧ d < n) (fun d => f d * f (n / d))]
      have hA : (A068068 n : ℚ) = ∑ d ∈ n.divisors, gA d * gA (n / d) := by
        rw [← AA_apply, ← gg_eq, ArithmeticFunction.mul_apply,
          Nat.sum_divisorsAntidiagonal (fun a b => gA a * gA b)]
      have hS : ∑ d ∈ n.divisors.filter (fun d => 1 < d ∧ d < n), f d * f (n / d)
          = ∑ d ∈ n.divisors.filter (fun d => 1 < d ∧ d < n), gA d * gA (n / d) := by
        refine Finset.sum_congr rfl fun d hd => ?_
        obtain ⟨hdn, hd1, hdlt⟩ := Finset.mem_filter.mp hd
        have hdvd := (Nat.mem_divisors.mp hdn).1
        rw [ih d hdlt (by omega), ih (n / d) (Nat.div_lt_self (by omega) hd1)
          (Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) (by omega))]
      rw [hA, hS, conv_split n h1, Nat.div_one, Nat.div_self (by omega), gA_one]
      ring
    · have h : n = 1 := by omega
      subst h
      rw [f, dif_pos le_rfl, gA_one]

lemma P_G {p : ℕ} (hp : p.Prime) (e : ℕ) : P (G p e) ((2 - p % 2) * e - s2 e) := by
  rcases hp.eq_two_or_odd with rfl | hp1
  · have h := P_c e
    simpa [G] using h
  · have hp2 : p ≠ 2 := by rintro rfl; omega
    have h := P_c (e / 2)
    have he : 2 * (e / 2) - s2 (e / 2) = (2 - p % 2) * e - s2 e := by
      rw [hp1, s2_rec e]; omega
    rw [he] at h
    simpa [G, hp2] using h

/-- the exponent of the denominator -/
def expo (n : ℕ) : ℕ :=
  ∑ p ∈ n.primeFactors, ((2 - p % 2) * n.factorization p - s2 (n.factorization p))

lemma P_gA (n : ℕ) (hn : n ≠ 0) : P (gA n) (expo n) := by
  rw [gA_apply n hn]
  exact P_prod _ _ _ fun p hp => P_G (Nat.prime_of_mem_primeFactors hp) _

lemma a_eq (n : ℕ) (hn : 0 < n) : a n = 2 ^ expo n := by
  unfold a
  rw [f_eq_g n hn]
  exact P_den (P_gA n hn.ne')

lemma a_one : a 1 = 1 := by
  rw [a_eq 1 one_pos]; simp [expo]

lemma a_mul (m n : ℕ) (hm : 0 < m) (hn : 0 < n) (h : Nat.Coprime m n) :
    a (m * n) = a m * a n := by
  rw [a_eq m hm, a_eq n hn, ← pow_add]
  unfold a
  rw [f_eq_g _ (Nat.mul_pos hm hn), gA_mult.map_mul_of_coprime h]
  exact P_den (P_mul (P_gA m hm.ne') (P_gA n hn.ne'))

lemma isMult_a : IsMult a := ⟨a_one, a_mul⟩

lemma a_prime_pow {p : ℕ} (hp : p.Prime) (e : ℕ) :
    a (p ^ e) = 2 ^ ((2 - p % 2) * e - s2 e) := by
  rcases Nat.eq_zero_or_pos e with rfl | he
  · rw [pow_zero, a_one]; simp [s2]
  · rw [a_eq _ (pow_pos hp.pos e)]
    unfold expo
    rw [Nat.primeFactors_prime_pow he.ne' hp, Finset.sum_singleton, Nat.factorization_pow_self hp]

lemma A005187_eq (e : ℕ) : A005187 e = 2 * e - s2 e := by
  induction e using Nat.strong_induction_on with
  | _ e ih =>
    rcases e with _ | n
    · simp [A005187, s2]
    · rw [A005187, ih ((n + 1) / 2) (by omega), s2_rec (n + 1)]
      have := s2_le ((n + 1) / 2)
      omega

lemma a_formula (n : ℕ) (hn : 0 < n) : a n = A006519 n * A317934 n := by
  rw [a_eq n hn]
  unfold A006519 A317934
  rw [Finset.prod_pow_eq_pow_sum, ← pow_add]
  congr 1
  unfold expo
  have key : ∀ p ∈ n.primeFactors,
      (2 - p % 2) * n.factorization p - s2 (n.factorization p)
        = (if p = 2 then n.factorization p else 0) + A011371 (n.factorization p) := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hle := s2_le (n.factorization p)
    change _ = _ + (n.factorization p - s2 (n.factorization p))
    rcases hpp.eq_two_or_odd with rfl | hp1
    · rw [if_pos rfl]
      have : (2 - 2 % 2) * n.factorization 2 = 2 * n.factorization 2 := by norm_num
      rw [this]; omega
    · have hp2 : p ≠ 2 := by rintro rfl; omega
      rw [if_neg hp2, hp1]; omega
  rw [Finset.sum_congr rfl key, Finset.sum_add_distrib, Finset.sum_ite_eq']
  congr 1
  rw [← Nat.factorization_def n Nat.prime_two]
  split_ifs with h2
  · rfl
  · symm
    apply Nat.factorization_eq_zero_of_not_dvd
    intro hd
    exact h2 (Nat.mem_primeFactors.mpr ⟨Nat.prime_two, hd, hn.ne'⟩)

end A318314P

theorem OMA.solution : type_of% @OMA.S_oeis_a318314.main := by
  refine ⟨A318314P.a_formula, ⟨A318314P.isMult_a, ?_, ?_⟩, A318314P.isMult_a, ?_⟩
  · intro e
    rw [A318314P.A005187_eq e]
    exact A318314P.a_prime_pow Nat.prime_two e
  · intro p e hp hp2
    have h := A318314P.a_prime_pow hp e
    have hp1 : p % 2 = 1 := (hp.eq_two_or_odd).resolve_left hp2
    rw [hp1] at h
    rw [h]
    unfold OMA.S_oeis_a318314.A011371
    simp [A318314P.s2]
  · intro p e hp
    exact A318314P.a_prime_pow hp e
