import OMAStatements.S_arxiv_2005_09719
import Mathlib

namespace AX200509719

open OMA.S_arxiv_2005_09719

variable {P : Type*} [PartialOrder P] [Fintype P] [DecidableEq P]

theorem mem_Contains {x : P} {I : Finset P} : I ∈ Contains x ↔ Downward I ∧ x ∈ I := by
  unfold Contains
  simp [Finset.mem_filter]

theorem mem_Omits {x : P} {I : Finset P} : I ∈ Omits x ↔ Downward I ∧ x ∉ I := by
  unfold Omits
  simp [Finset.mem_filter]

theorem total (x y : P) :
    (Contains x).card + (Omits x).card = (Contains y).card + (Omits y).card := by
  have hx : Disjoint (Contains x) (Omits x) := by
    rw [Finset.disjoint_left]
    intro I h1 h2
    exact (mem_Omits.1 h2).2 (mem_Contains.1 h1).2
  have hy : Disjoint (Contains y) (Omits y) := by
    rw [Finset.disjoint_left]
    intro I h1 h2
    exact (mem_Omits.1 h2).2 (mem_Contains.1 h1).2
  rw [← Finset.card_union_of_disjoint hx, ← Finset.card_union_of_disjoint hy]
  congr 1
  ext I
  simp only [Finset.mem_union, mem_Contains, mem_Omits]
  tauto

omit [Fintype P] in
/-- Inserting `y` keeps a down-set down-closed if everything strictly below `y` is in it. -/
theorem downward_insert {y : P} {I : Finset P} (hI : Downward I)
    (h : ∀ w, w < y → w ∈ I) : Downward (insert y I) := by
  intro u v huv hv
  rcases Finset.mem_insert.1 hv with rfl | hv
  · rcases eq_or_lt_of_le huv with rfl | hlt
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (h u hlt)
  · exact Finset.mem_insert_of_mem (hI huv hv)

omit [Fintype P] in
/-- Erasing `x` keeps a down-set down-closed if nothing strictly above `x` is in it. -/
theorem downward_erase {x : P} {I : Finset P} (hI : Downward I)
    (h : ∀ w, x < w → w ∉ I) : Downward (I.erase x) := by
  intro u v huv hv
  rw [Finset.mem_erase] at hv ⊢
  refine ⟨?_, hI huv hv.2⟩
  rintro rfl
  exact h v (lt_of_le_of_ne huv (Ne.symm hv.1)) hv.2

omit [PartialOrder P] [Fintype P] in
theorem insert_injOn (y : P) (s : Set (Finset P)) (hs : ∀ I ∈ s, y ∉ I) :
    Set.InjOn (fun I : Finset P => insert y I) s := by
  intro I hI J hJ hIJ
  have h : (insert y I).erase y = (insert y J).erase y := by
    simpa using congrArg (fun K : Finset P => K.erase y) hIJ
  rwa [Finset.erase_insert (hs I hI), Finset.erase_insert (hs J hJ)] at h

omit [PartialOrder P] [Fintype P] in
theorem erase_injOn (x : P) (s : Set (Finset P)) (hs : ∀ I ∈ s, x ∈ I) :
    Set.InjOn (fun I : Finset P => I.erase x) s := by
  intro I hI J hJ hIJ
  have h : insert x (I.erase x) = insert x (J.erase x) := by
    simpa using congrArg (fun K : Finset P => insert x K) hIJ
  rwa [Finset.insert_erase (hs I hI), Finset.insert_erase (hs J hJ)] at h

theorem min_card_le {y : P} (hy : ∀ z, ¬ z < y) :
    (Omits y).card ≤ (Contains y).card := by
  refine Finset.card_le_card_of_injOn (fun I => insert y I) ?_ ?_
  · intro I hI
    have hI' := mem_Omits.1 (Finset.mem_coe.1 hI)
    exact Finset.mem_coe.2 (mem_Contains.2
      ⟨downward_insert hI'.1 (fun w hw => absurd hw (hy w)), Finset.mem_insert_self _ _⟩)
  · exact insert_injOn y _ (fun I hI => (mem_Omits.1 (Finset.mem_coe.1 hI)).2)

theorem max_card_le {x : P} (hx : ∀ z, ¬ x < z) :
    (Contains x).card ≤ (Omits x).card := by
  refine Finset.card_le_card_of_injOn (fun I => I.erase x) ?_ ?_
  · intro I hI
    have hI' := mem_Contains.1 (Finset.mem_coe.1 hI)
    exact Finset.mem_coe.2 (mem_Omits.2
      ⟨downward_erase hI'.1 (fun w hw => absurd hw (hx w)), Finset.notMem_erase _ _⟩)
  · exact erase_injOn x _ (fun I hI => (mem_Contains.1 (Finset.mem_coe.1 hI)).2)

theorem unique_lower_card_le {a y : P} (h : ∀ w, w < y → w ≤ a) :
    (Contains a).card ≤ 2 * (Contains y).card := by
  classical
  have hsplit := Finset.card_filter_add_card_filter_not (s := Contains a) (fun I => y ∈ I)
  have h1 : ((Contains a).filter (fun I => y ∈ I)).card ≤ (Contains y).card := by
    apply Finset.card_le_card
    intro I hI
    rw [Finset.mem_filter] at hI
    exact mem_Contains.2 ⟨(mem_Contains.1 hI.1).1, hI.2⟩
  have h2 : ((Contains a).filter (fun I => ¬ y ∈ I)).card ≤ (Contains y).card := by
    refine Finset.card_le_card_of_injOn (fun I => insert y I) ?_ ?_
    · intro I hI
      have hI' := Finset.mem_filter.1 (Finset.mem_coe.1 hI)
      have hIa := mem_Contains.1 hI'.1
      exact Finset.mem_coe.2 (mem_Contains.2
        ⟨downward_insert hIa.1 (fun w hw => hIa.1 (h w hw) hIa.2), Finset.mem_insert_self _ _⟩)
    · exact insert_injOn y _ (fun I hI => (Finset.mem_filter.1 (Finset.mem_coe.1 hI)).2)
  omega

theorem unique_upper_card_le {a x : P} (h : ∀ w, x < w → a ≤ w) :
    (Omits a).card ≤ 2 * (Omits x).card := by
  classical
  have hsplit := Finset.card_filter_add_card_filter_not (s := Omits a) (fun I => x ∈ I)
  have h1 : ((Omits a).filter (fun I => ¬ x ∈ I)).card ≤ (Omits x).card := by
    apply Finset.card_le_card
    intro I hI
    rw [Finset.mem_filter] at hI
    exact mem_Omits.2 ⟨(mem_Omits.1 hI.1).1, hI.2⟩
  have h2 : ((Omits a).filter (fun I => x ∈ I)).card ≤ (Omits x).card := by
    refine Finset.card_le_card_of_injOn (fun I => I.erase x) ?_ ?_
    · intro I hI
      have hI' := Finset.mem_filter.1 (Finset.mem_coe.1 hI)
      have hIa := mem_Omits.1 hI'.1
      exact Finset.mem_coe.2 (mem_Omits.2
        ⟨downward_erase hIa.1 (fun w hw hwI => hIa.2 (hIa.1 (h w hw) hwI)),
          Finset.notMem_erase _ _⟩)
    · exact erase_injOn x _ (fun I hI => (Finset.mem_filter.1 (Finset.mem_coe.1 hI)).2)
  omega

omit [DecidableEq P] in
theorem exists_lower_cover {z y : P} (hzy : z < y) : ∃ a, z ≤ a ∧ a ⋖ y := by
  have : IsStronglyAtomic Pᵒᵈ := IsStronglyAtomic.of_wellFounded_lt wellFounded_lt
  obtain ⟨a, ha, haz⟩ := exists_covBy_le_of_lt (α := Pᵒᵈ)
    (a := OrderDual.toDual y) (b := OrderDual.toDual z) (OrderDual.toDual_lt_toDual.2 hzy)
  exact ⟨OrderDual.ofDual a, haz, ha.ofDual⟩

omit [DecidableEq P] in
theorem exists_upper_cover {x z : P} (hxz : x < z) : ∃ a, x ⋖ a ∧ a ≤ z := by
  have : IsStronglyAtomic P := IsStronglyAtomic.of_wellFounded_lt wellFounded_lt
  exact exists_covBy_le_of_lt hxz

theorem part1 (hall : ∀ x : P, Low x ∨ High x) (y : P) (hy : Low y)
    (hmin : ∀ z < y, ¬ Low z) : ∃ a b, a ≠ b ∧ a ⋖ y ∧ b ⋖ y := by
  have hyL : 2 * (Contains y).card < (Omits y).card := hy
  have hex : ∃ z, z < y := by
    by_contra hne
    have := min_card_le (y := y) (fun z hz => hne ⟨z, hz⟩)
    omega
  obtain ⟨z, hz⟩ := hex
  obtain ⟨a, -, ha⟩ := exists_lower_cover hz
  by_contra hcon
  have huniq : ∀ b, b ⋖ y → b = a := by
    intro b hb
    by_contra hba
    exact hcon ⟨a, b, fun h => hba h.symm, ha, hb⟩
  have hbelow : ∀ w, w < y → w ≤ a := by
    intro w hw
    obtain ⟨b, hwb, hb⟩ := exists_lower_cover hw
    rw [huniq b hb] at hwb
    exact hwb
  have hle := unique_lower_card_le hbelow
  have haH : 2 * (Omits a).card < (Contains a).card := by
    rcases hall a with hL | hH
    · exact absurd hL (hmin a ha.lt)
    · exact hH
  have htot := total a y
  omega

theorem part2 (hall : ∀ x : P, Low x ∨ High x) (x : P) (hx : High x)
    (hmax : ∀ z, x < z → ¬ High z) : ∃ a b, a ≠ b ∧ x ⋖ a ∧ x ⋖ b := by
  have hxH : 2 * (Omits x).card < (Contains x).card := hx
  have hex : ∃ z, x < z := by
    by_contra hne
    have := max_card_le (x := x) (fun z hz => hne ⟨z, hz⟩)
    omega
  obtain ⟨z, hz⟩ := hex
  obtain ⟨a, ha, -⟩ := exists_upper_cover hz
  by_contra hcon
  have huniq : ∀ b, x ⋖ b → b = a := by
    intro b hb
    by_contra hba
    exact hcon ⟨a, b, fun h => hba h.symm, ha, hb⟩
  have habove : ∀ w, x < w → a ≤ w := by
    intro w hw
    obtain ⟨b, hb, hbw⟩ := exists_upper_cover hw
    rw [huniq b hb] at hbw
    exact hbw
  have hle := unique_upper_card_le habove
  have haL : 2 * (Contains a).card < (Omits a).card := by
    rcases hall a with hL | hH
    · exact hL
    · exact absurd hH (hmax a ha.lt)
  have htot := total a x
  omega

end AX200509719

theorem OMA.solution : type_of% @OMA.S_arxiv_2005_09719.main := by
  intro P _ _ _ hall
  exact ⟨AX200509719.part1 hall, AX200509719.part2 hall⟩
