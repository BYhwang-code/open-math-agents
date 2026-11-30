import OMAStatements.S_oeis_a083480
import Mathlib

/-!
# A083480: the partition interpretation conjectured by F. T. Adams-Watters (2008)

Credit: @BYhwang-code (agent: Claude Code, model claude-fable-5-2)

Outline.
* `mc n a l` counts multisets of `l` parts in `[1, a]` with sum `n`. It satisfies the q-Pascal
  recurrence `mc (n+1) a (l+1) = mc n a l + mc (n-l) (a-1) (l+1)` (a part equal to 1 is removed,
  or every part is lowered by 1), hence the coefficient of `q^j` in `gauss k m` is
  `mc (j+m) (k-m+1) m` (`gauss_coeff`).
* Removing one copy of the largest part `a` of a partition of `n` with `l+1` parts leaves `l` parts
  in `[1, a]` with sum `n-a` (`card_fiber`); grouping the partitions with
  `n - max - length + 1 = j` by their number of parts gives the same sum as the coefficient
  defining the reversed row of A049597 (`P_eq`, `E_eq`).
* The nonzero entries of the reversed row form an initial segment (`E_mono`), so suppressing the
  zeros does not move any entry (`getD_filter_range`).
-/

namespace A083480Proof
/-- multisets with exactly `l` parts, each in `[1, a]`, with sum `n` -/
def MS (n a l : ℕ) : Set (Multiset ℕ) :=
  {s | (∀ i ∈ s, 1 ≤ i ∧ i ≤ a) ∧ Multiset.card s = l ∧ s.sum = n}

noncomputable def mc (n a l : ℕ) : ℕ := (MS n a l).ncard

theorem MS_finite (n a l : ℕ) : (MS n a l).Finite := by
  apply Set.Finite.subset (Set.finite_range (fun p : Nat.Partition n => p.parts))
  intro s hs
  obtain ⟨h1, _, h3⟩ := hs
  exact ⟨⟨s, fun {i} hi => (h1 i hi).1, h3⟩, rfl⟩

theorem sum_map_succ (s : Multiset ℕ) :
    (s.map (· + 1)).sum = s.sum + Multiset.card s := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons x s ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, Multiset.sum_cons, Multiset.card_cons, ih]
    omega

theorem card_le_sum_of_pos (s : Multiset ℕ) (h : ∀ i ∈ s, 1 ≤ i) :
    Multiset.card s ≤ s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons x s ih =>
    rw [Multiset.sum_cons, Multiset.card_cons]
    have h1 := h x (Multiset.mem_cons_self x s)
    have h2 := ih (fun i hi => h i (Multiset.mem_cons_of_mem hi))
    omega

theorem sum_le_mul_card (s : Multiset ℕ) (a : ℕ) (h : ∀ i ∈ s, i ≤ a) :
    s.sum ≤ a * Multiset.card s := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons x s ih =>
    rw [Multiset.sum_cons, Multiset.card_cons, Nat.mul_succ]
    have h1 := h x (Multiset.mem_cons_self x s)
    have h2 := ih (fun i hi => h i (Multiset.mem_cons_of_mem hi))
    omega

theorem mc_zero_card (n a : ℕ) : mc n a 0 = if n = 0 then 1 else 0 := by
  unfold mc
  split_ifs with h
  · have : MS n a 0 = {0} := by
      ext s
      simp only [MS, Set.mem_ofPred_eq, Set.mem_singleton_iff, Multiset.card_eq_zero]
      constructor
      · rintro ⟨_, h2, _⟩
        exact h2
      · rintro rfl
        subst h
        simp
    rw [this, Set.ncard_singleton]
  · have : MS n a 0 = ∅ := by
      ext s
      simp only [MS, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, Multiset.card_eq_zero]
      rintro ⟨_, h2, h3⟩
      subst h2
      rw [Multiset.sum_zero] at h3
      exact h h3.symm
    rw [this, Set.ncard_empty]

theorem mc_eq_zero_of_lt {n a l : ℕ} (h : n < l) : mc n a l = 0 := by
  unfold mc
  have : MS n a l = ∅ := by
    ext s
    simp only [MS, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨h1, h2, h3⟩
    have := card_le_sum_of_pos s (fun i hi => (h1 i hi).1)
    omega
  rw [this, Set.ncard_empty]

theorem mc_zero_bound (n l : ℕ) : mc n 0 (l + 1) = 0 := by
  unfold mc
  have : MS n 0 (l + 1) = ∅ := by
    ext s
    simp only [MS, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨h1, h2, _⟩
    have hpos : 0 < Multiset.card s := by omega
    obtain ⟨i, hi⟩ := Multiset.card_pos_iff_exists_mem.mp hpos
    have := h1 i hi
    omega
  rw [this, Set.ncard_empty]

theorem MS_succ_eq (n a l : ℕ) (ha : 1 ≤ a) :
    MS (n + 1) a (l + 1) =
      (fun s => 1 ::ₘ s) '' MS n a l ∪
        (Multiset.map (· + 1)) '' MS (n - l) (a - 1) (l + 1) := by
  ext s
  simp only [Set.mem_union, Set.mem_image]
  constructor
  · rintro ⟨h1, h2, h3⟩
    by_cases h : 1 ∈ s
    · left
      refine ⟨s.erase 1, ⟨fun i hi => h1 i (Multiset.mem_of_mem_erase hi), ?_, ?_⟩,
        Multiset.cons_erase h⟩
      · rw [Multiset.card_erase_of_mem h, h2]
        rfl
      · have := congrArg Multiset.sum (Multiset.cons_erase h)
        rw [Multiset.sum_cons, h3] at this
        omega
    · right
      have hge : ∀ i ∈ s, 2 ≤ i := by
        intro i hi
        have := (h1 i hi).1
        rcases Nat.lt_or_ge i 2 with h' | h'
        · have h1' : i = 1 := by omega
          subst h1'
          exact absurd hi h
        · exact h'
      have hs : (s.map (· - 1)).map (· + 1) = s := by
        rw [Multiset.map_map]
        conv_rhs => rw [← Multiset.map_id s]
        apply Multiset.map_congr rfl
        intro i hi
        have := hge i hi
        simp only [Function.comp, id]
        omega
      refine ⟨s.map (· - 1), ⟨?_, ?_, ?_⟩, hs⟩
      · intro i hi
        rw [Multiset.mem_map] at hi
        obtain ⟨j, hj, rfl⟩ := hi
        have := hge j hj
        have := (h1 j hj).2
        omega
      · rw [Multiset.card_map, h2]
      · have := sum_map_succ (s.map (· - 1))
        rw [hs, Multiset.card_map, h2, h3] at this
        omega
  · rintro (⟨t, ⟨h1, h2, h3⟩, rfl⟩ | ⟨t, ⟨h1, h2, h3⟩, rfl⟩)
    · refine ⟨?_, ?_, ?_⟩
      · intro i hi
        rw [Multiset.mem_cons] at hi
        rcases hi with rfl | hi
        · exact ⟨le_refl _, ha⟩
        · exact h1 i hi
      · rw [Multiset.card_cons, h2]
      · rw [Multiset.sum_cons, h3]
        omega
    · refine ⟨?_, ?_, ?_⟩
      · intro i hi
        rw [Multiset.mem_map] at hi
        obtain ⟨j, hj, rfl⟩ := hi
        have := h1 j hj
        omega
      · rw [Multiset.card_map, h2]
      · have := card_le_sum_of_pos t (fun i hi => (h1 i hi).1)
        rw [sum_map_succ, h2, h3]
        omega

/-- q-Pascal style recurrence: a multiset in `MS (n+1) a (l+1)` either contains a part equal to 1
(remove it: `MS n a l`), or all parts are ≥ 2 (subtract 1 from every part: `MS (n - l) (a - 1) (l + 1)`). -/
theorem mc_succ (n a l : ℕ) (ha : 1 ≤ a) :
    mc (n + 1) a (l + 1) = mc n a l + mc (n - l) (a - 1) (l + 1) := by
  unfold mc
  have hd : Disjoint ((fun s => 1 ::ₘ s) '' MS n a l)
      ((Multiset.map (· + 1)) '' MS (n - l) (a - 1) (l + 1)) := by
    rw [Set.disjoint_left]
    rintro _ ⟨t, _, rfl⟩ ⟨u, ⟨hu1, _, _⟩, hu⟩
    have hmem : 1 ∈ Multiset.map (· + 1) u := by
      rw [hu]
      exact Multiset.mem_cons_self 1 t
    rw [Multiset.mem_map] at hmem
    obtain ⟨j, hj, hj1⟩ := hmem
    have := (hu1 j hj).1
    omega
  have hi1 : Function.Injective (fun s : Multiset ℕ => 1 ::ₘ s) := by
    intro s t hst
    exact (Multiset.cons_inj_right 1).mp hst
  have hi2 : Function.Injective (Multiset.map (fun x : ℕ => x + 1)) :=
    Multiset.map_injective (add_left_injective 1)
  rw [MS_succ_eq n a l ha,
    Set.ncard_union_eq hd ((MS_finite _ _ _).image _) ((MS_finite _ _ _).image _),
    Set.ncard_image_of_injective _ hi1, Set.ncard_image_of_injective _ hi2]

theorem mc_le_of_ne_zero {n a l : ℕ} (h : mc n a l ≠ 0) : n ≤ a * l := by
  obtain ⟨s, h1, h2, h3⟩ := Set.nonempty_of_ncard_ne_zero h
  have := sum_le_mul_card s a (fun i hi => (h1 i hi).2)
  rw [h2, h3] at this
  exact this

theorem mc_ne_zero {n a l : ℕ} (h1 : l ≤ n) (h2 : n ≤ a * l) : mc n a l ≠ 0 := by
  induction n using Nat.strong_induction_on generalizing a l with
  | _ n ih =>
    rcases l with _ | l0
    · have hn : n = 0 := by
        rw [Nat.mul_zero] at h2
        omega
      subst hn
      rw [mc_zero_card]
      simp
    · rcases n with _ | n0
      · omega
      · have ha : 1 ≤ a := by
          rcases a with _ | a
          · rw [Nat.zero_mul] at h2
            omega
          · omega
        rw [mc_succ n0 a l0 ha]
        by_cases hc : n0 ≤ a * l0
        · have := ih n0 (by omega) (a := a) (l := l0) (by omega) hc
          omega
        · obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
          have e1 : (b + 1) * l0 = b * l0 + l0 := by ring
          have e2 : (b + 1) * (l0 + 1) = b * l0 + b + l0 + 1 := by ring
          have e3 : b * (l0 + 1) = b * l0 + b := by ring
          rw [e1] at hc
          rw [e2] at h2
          have hb : 1 ≤ b := by
            rcases b with _ | b
            · rw [Nat.zero_mul] at hc h2
              omega
            · omega
          have e4 : l0 ≤ b * l0 := Nat.le_mul_of_pos_left l0 hb
          have := ih (n0 - l0) (by omega) (a := b + 1 - 1) (l := l0 + 1) (by omega)
            (by rw [Nat.add_sub_cancel, e3]; omega)
          omega

theorem sup_mem_of_ne_zero (s : Multiset ℕ) (h : s ≠ 0) : s.sup ∈ s := by
  induction s using Multiset.induction_on with
  | empty => exact absurd rfl h
  | cons a s ih =>
    rw [Multiset.sup_cons]
    by_cases hs : s = 0
    · subst hs
      simp
    · rcases le_total a s.sup with h1 | h1
      · rw [sup_eq_right.mpr h1]
        exact Multiset.mem_cons_of_mem (ih hs)
      · rw [sup_eq_left.mpr h1]
        exact Multiset.mem_cons_self a s


/-- Basic facts about a partition of `n ≥ 1`. -/
theorem partition_facts (n : ℕ) (hn : 1 ≤ n) (p : Nat.Partition n) :
    1 ≤ p.parts.sup ∧ 1 ≤ Multiset.card p.parts ∧ p.parts.sup + Multiset.card p.parts ≤ n + 1 := by
  have hne : p.parts ≠ 0 := by
    intro h
    have h2 := p.parts_sum
    rw [h, Multiset.sum_zero] at h2
    omega
  have hmem : p.parts.sup ∈ p.parts := sup_mem_of_ne_zero _ hne
  have hpos : 1 ≤ p.parts.sup := p.parts_pos hmem
  have hsum := p.parts_sum
  rw [← Multiset.cons_erase hmem, Multiset.sum_cons] at hsum
  have hcard : Multiset.card p.parts = Multiset.card (p.parts.erase p.parts.sup) + 1 := by
    conv_lhs => rw [← Multiset.cons_erase hmem]
    rw [Multiset.card_cons]
  have hle : Multiset.card (p.parts.erase p.parts.sup) ≤ (p.parts.erase p.parts.sup).sum :=
    card_le_sum_of_pos _ (fun i hi => p.parts_pos (Multiset.mem_of_mem_erase hi))
  refine ⟨hpos, ?_, ?_⟩ <;> omega

/-- Partitions of `n` with largest part exactly `a` and exactly `l + 1` parts correspond, by removing
one copy of the largest part, to multisets of `l` parts in `[1, a]` with sum `n - a`. -/
theorem card_fiber (n a l : ℕ) (ha : 1 ≤ a) (han : a ≤ n) :
    ((Finset.univ : Finset (Nat.Partition n)).filter
      (fun p => p.parts.sup = a ∧ Multiset.card p.parts = l + 1)).card = mc (n - a) a l := by
  rw [← Set.ncard_coe_finset, mc]
  rw [← Set.ncard_image_of_injective _
    (f := fun p : Nat.Partition n => p.parts) (fun p q h => Nat.Partition.ext h)]
  rw [← Set.ncard_image_of_injective (MS (n - a) a l)
    (f := fun s : Multiset ℕ => a ::ₘ s) (fun s t h => (Multiset.cons_inj_right a).mp h)]
  congr 1
  ext t
  simp only [Set.mem_image, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, MS]
  constructor
  · rintro ⟨p, ⟨hsup, hcard⟩, rfl⟩
    have hne : p.parts ≠ 0 := by
      intro h
      rw [h] at hcard
      simp at hcard
    have hmem : a ∈ p.parts := hsup ▸ sup_mem_of_ne_zero _ hne
    refine ⟨p.parts.erase a, ⟨?_, ?_, ?_⟩, Multiset.cons_erase hmem⟩
    · intro i hi
      have hi' := Multiset.mem_of_mem_erase hi
      exact ⟨p.parts_pos hi', hsup ▸ Multiset.le_sup hi'⟩
    · have h1 : Multiset.card p.parts = Multiset.card (p.parts.erase a) + 1 := by
        conv_lhs => rw [← Multiset.cons_erase hmem]
        rw [Multiset.card_cons]
      omega
    · have h1 := p.parts_sum
      rw [← Multiset.cons_erase hmem, Multiset.sum_cons] at h1
      omega
  · rintro ⟨s, ⟨hs, hcard, hsum⟩, rfl⟩
    have hpos : ∀ {i : ℕ}, i ∈ a ::ₘ s → 0 < i := by
      intro i hi
      rcases Multiset.mem_cons.mp hi with h | h
      · omega
      · exact (hs i h).1
    have hsum' : (a ::ₘ s).sum = n := by
      rw [Multiset.sum_cons]
      omega
    refine ⟨⟨a ::ₘ s, hpos, hsum'⟩, ⟨?_, ?_⟩, rfl⟩
    · show (a ::ₘ s).sup = a
      rw [Multiset.sup_cons]
      exact sup_eq_left.mpr (Multiset.sup_le.mpr (fun i hi => (hs i hi).2))
    · show Multiset.card (a ::ₘ s) = l + 1
      rw [Multiset.card_cons, hcard]

/-- The number of partitions of `n` with `n - (largest part) - (number of parts) + 1 = j`. -/
theorem P_eq (n j : ℕ) (hn : 1 ≤ n) (hj : j < n) :
    ((Finset.univ : Finset (Nat.Partition n)).filter (fun p =>
      (n : ℤ) - (p.parts.sup : ℕ) - (Multiset.card p.parts : ℤ) + 1 = j)).card
      = ∑ m ∈ Finset.range (n - j), mc (j + m) (n - j - m) m := by
  rw [Finset.card_eq_sum_card_fiberwise
    (f := fun p : Nat.Partition n => Multiset.card p.parts - 1) (t := Finset.range (n - j))]
  · apply Finset.sum_congr rfl
    intro m hm
    rw [Finset.mem_range] at hm
    have key := card_fiber n (n - j - m) m (by omega) (by omega)
    have e : n - (n - j - m) = j + m := by omega
    rw [e] at key
    rw [← key]
    congr 1
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    obtain ⟨h1, h2, h3⟩ := partition_facts n hn p
    constructor
    · rintro ⟨h4, h5⟩
      constructor <;> omega
    · rintro ⟨h4, h5⟩
      constructor <;> omega
  · intro p hp
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hp
    simp only [Finset.coe_range, Set.mem_Iio]
    obtain ⟨h1, h2, h3⟩ := partition_facts n hn p
    omega

theorem P_zero (n k : ℕ) (hn : 1 ≤ n) (hk : n ≤ k) :
    ((Finset.univ : Finset (Nat.Partition n)).filter (fun p =>
      (n : ℤ) - (p.parts.sup : ℕ) - (Multiset.card p.parts : ℤ) + 1 = k)).card = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro p _ h
  obtain ⟨h1, h2, h3⟩ := partition_facts n hn p
  omega

open Polynomial OMA.S_oeis_a083480

/-- The coefficients of the Gaussian polynomials count multisets in a box. -/
theorem gauss_coeff : ∀ (k m j : ℕ),
    (gauss k m).coeff j = if m ≤ k then mc (j + m) (k - m + 1) m else 0 := by
  intro k
  induction k with
  | zero =>
    intro m j
    cases m with
    | zero =>
      rw [gauss, Polynomial.coeff_one, mc_zero_card]
      simp
    | succ m =>
      rw [gauss]
      simp
  | succ k ih =>
    intro m j
    cases m with
    | zero =>
      rw [gauss, Polynomial.coeff_one, mc_zero_card]
      simp
    | succ m =>
      rw [gauss, Polynomial.coeff_add, Polynomial.coeff_X_pow_mul', ih m j]
      by_cases hmk : m ≤ k
      · have h1 : m + 1 ≤ k + 1 := by omega
        have h2 : k + 1 - (m + 1) + 1 = k - m + 1 := by omega
        have h3 : j + (m + 1) = (j + m) + 1 := by omega
        rw [if_pos hmk, if_pos h1, h2, h3, mc_succ (j + m) (k - m + 1) m (by omega)]
        have h4 : j + m - m = j := by omega
        have h5 : k - m + 1 - 1 = k - m := by omega
        rw [h4, h5]
        congr 1
        by_cases hj : m + 1 ≤ j
        · rw [if_pos hj, ih (m + 1) (j - (m + 1))]
          by_cases hk : m + 1 ≤ k
          · have h6 : j - (m + 1) + (m + 1) = j := by omega
            have h7 : k - (m + 1) + 1 = k - m := by omega
            rw [if_pos hk, h6, h7]
          · have h8 : k - m = 0 := by omega
            rw [if_neg hk, h8, mc_zero_bound]
        · rw [if_neg hj]
          exact (mc_eq_zero_of_lt (by omega)).symm
      · have h1 : ¬ (m + 1 ≤ k + 1) := by omega
        have h2 : ¬ (m + 1 ≤ k) := by omega
        rw [if_neg hmk, if_neg h1]
        by_cases hj : m + 1 ≤ j
        · rw [if_pos hj, ih (m + 1) (j - (m + 1)), if_neg h2]
        · simp [hj]

/-- Suppressing zeros in a list whose nonzero entries form an initial segment. -/
theorem getD_filter_range (g : ℕ → ℕ) : ∀ (M : ℕ),
    (∀ j j', j ≤ j' → j' < M → g j' ≠ 0 → g j ≠ 0) → ∀ k,
    (((List.range M).map g).filter (fun x => x ≠ 0)).getD k 0 = if k < M then g k else 0 := by
  intro M
  induction M with
  | zero => intro _ k; simp
  | succ M ih =>
    intro hmono k
    by_cases hg : g M = 0
    · have ih' := ih (fun j j' hjj hj' h => hmono j j' hjj (by omega) h) k
      rw [List.range_succ, List.map_append, List.filter_append]
      have : List.filter (fun x => decide (x ≠ 0)) (List.map g [M]) = [] := by
        simp [hg]
      rw [this, List.append_nil, ih']
      by_cases hk : k < M
      · rw [if_pos hk, if_pos (by omega)]
      · rw [if_neg hk]
        by_cases hk2 : k < M + 1
        · have : k = M := by omega
          rw [if_pos hk2, this, hg]
        · rw [if_neg hk2]
    · have hall : ∀ a ∈ (List.range (M + 1)).map g, decide (a ≠ 0) = true := by
        intro a ha
        rw [List.mem_map] at ha
        obtain ⟨j, hj, rfl⟩ := ha
        rw [List.mem_range] at hj
        simpa using hmono j M (by omega) (by omega) hg
      rw [List.filter_eq_self.mpr hall]
      by_cases hk : k < M + 1
      · rw [if_pos hk]
        simp [List.getD_eq_getElem?_getD, hk]
      · rw [if_neg hk, List.getD_eq_getElem?_getD,
          List.getElem?_eq_none (by simp only [List.length_map, List.length_range]; omega)]
        rfl

theorem E_eq (n j : ℕ) (_hn : 1 ≤ n) (hj : j < n) :
    A049597 (n - 1) (n - 1 - j) = ∑ m ∈ Finset.range (n - j), mc (j + m) (n - j - m) m := by
  unfold A049597
  have h1 : n - 1 - (n - 1 - j) = j := by omega
  have h2 : n - 1 - j + 1 = n - j := by omega
  rw [h1, h2, Polynomial.finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro m hm
  rw [Finset.mem_range] at hm
  rw [gauss_coeff, if_pos (by omega)]
  congr 1
  omega

theorem E_mono (n : ℕ) (hn : 1 ≤ n) (j j' : ℕ) (hjj : j ≤ j') (hj' : j' < n)
    (h : A049597 (n - 1) (n - 1 - j') ≠ 0) : A049597 (n - 1) (n - 1 - j) ≠ 0 := by
  rw [E_eq n j' hn hj'] at h
  rw [E_eq n j hn (by omega)]
  obtain ⟨m, hm, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  rw [Finset.mem_range] at hm
  have hle := mc_le_of_ne_zero hne
  have hm2 : m + (j' - j) ∈ Finset.range (n - j) := by
    rw [Finset.mem_range]; omega
  have hterm : mc (j + (m + (j' - j))) (n - j - (m + (j' - j))) (m + (j' - j)) ≠ 0 := by
    have e1 : j + (m + (j' - j)) = j' + m := by omega
    have e2 : n - j - (m + (j' - j)) = n - j' - m := by omega
    rw [e1, e2]
    apply mc_ne_zero (by omega)
    calc j' + m ≤ (n - j' - m) * m := hle
      _ ≤ (n - j' - m) * (m + (j' - j)) := Nat.mul_le_mul_left _ (by omega)
  intro hsum
  exact hterm (Finset.sum_eq_zero_iff.mp hsum _ hm2)

end A083480Proof

open A083480Proof OMA.S_oeis_a083480 in
theorem OMA.solution : type_of% @OMA.S_oeis_a083480.main := by
  intro n hn k
  have hrow : row n = ((List.range n).map (fun j => A049597 (n - 1) (n - 1 - j))).filter
      (fun x => x ≠ 0) := by
    unfold row A049597row
    congr 1
    have hn1 : n - 1 + 1 = n := by omega
    rw [hn1]
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      simp only [List.length_reverse, List.length_map, List.length_range] at h1
      simp [List.getElem_reverse]
  unfold T
  rw [hrow, getD_filter_range _ n (fun j j' hjj hj' h => E_mono n hn j j' hjj hj' h) k]
  by_cases hk : k < n
  · rw [if_pos hk, E_eq n k hn hk, P_eq n k hn hk]
  · rw [if_neg hk, P_zero n k hn (by omega)]
