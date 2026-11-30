import OMAStatements.S_oeis_a331499
import Mathlib

namespace A331499

open OMA.S_oeis_a331499

theorem isDyck_nil : IsDyck [] := by
  constructor
  · simp
  · intro i; simp

theorem isDyck_append {a b : List Bool} (ha : IsDyck a) (hb : IsDyck b) : IsDyck (a ++ b) := by
  constructor
  · simp only [List.count_append]
    rw [ha.1, hb.1]
  · intro i
    simp only [List.take_append, List.count_append]
    exact add_le_add (ha.2 i) (hb.2 _)

theorem isDyck_wrap {a : List Bool} (ha : IsDyck a) : IsDyck (true :: (a ++ [false])) := by
  constructor
  · simp [List.count_append, ha.1]
  · intro i
    cases i with
    | zero => simp
    | succ j =>
      have h1 := ha.2 j
      have h2 : (List.take (j - a.length) [false]).count false ≤ 1 := by
        refine le_trans List.count_le_length ?_
        simp
      simp only [List.take_succ_cons, List.take_append, List.count_cons, List.count_append]
      simp
      omega

theorem isDyck_drop {a b : List Bool} (hab : IsDyck (a ++ b)) (ha : IsDyck a) : IsDyck b := by
  constructor
  · have := hab.1
    simp only [List.count_append] at this
    have := ha.1
    omega
  · intro i
    have h := hab.2 (a.length + i)
    rw [List.take_length_add_append] at h
    simp only [List.count_append] at h
    have := ha.1
    omega

theorem isDyck_takeL {a b : List Bool} (hab : IsDyck (a ++ b)) (hb : IsDyck b) : IsDyck a := by
  constructor
  · have := hab.1
    simp only [List.count_append] at this
    have := hb.1
    omega
  · intro i
    rcases le_total i a.length with h | h
    · have h' := hab.2 i
      rwa [List.take_append_of_le_length h] at h'
    · have h' := hab.2 a.length
      rw [List.take_left] at h'
      rwa [List.take_of_length_le h]

theorem pre_le {a b : List Bool} (hab : IsDyck (a ++ b)) : a.count false ≤ a.count true := by
  have h' := hab.2 a.length
  rwa [List.take_left] at h'

theorem not_isDyck_false {a t : List Bool} (ha : IsDyck a) : ¬ IsDyck (a ++ false :: t) := by
  intro h
  have h1 : IsDyck ((a ++ [false]) ++ t) := by simpa using h
  have h2 := pre_le h1
  simp only [List.count_append] at h2
  have := ha.1
  simp at h2
  omega

theorem not_isDyck_true {x t : List Bool} (hx : IsDyck x) : ¬ IsDyck (t ++ true :: x) := by
  intro h
  have h2 := pre_le h
  have h1 := h.1
  simp only [List.count_append, List.count_cons] at h1
  have := hx.1
  simp at h1
  omega

theorem prefix_unique {u u' r r' : List Bool} (hu : IsDyck u) (hu' : IsDyck u')
    (h : u ++ false :: r = u' ++ false :: r') : u = u' ∧ r = r' := by
  rcases List.append_eq_append_iff.mp h with ⟨a, h1, h2⟩ | ⟨a, h1, h2⟩
  · cases a with
    | nil => simp at h1 h2; exact ⟨h1.symm, h2⟩
    | cons b t =>
      simp at h2
      obtain ⟨rfl, -⟩ := h2
      exact absurd (h1 ▸ hu') (not_isDyck_false hu)
  · cases a with
    | nil => simp at h1 h2; exact ⟨h1, h2.symm⟩
    | cons b t =>
      simp at h2
      obtain ⟨rfl, -⟩ := h2
      exact absurd (h1 ▸ hu) (not_isDyck_false hu')

theorem suffix_unique {x x' r r' : List Bool} (hx : IsDyck x) (hx' : IsDyck x')
    (h : r ++ true :: x = r' ++ true :: x') : r = r' ∧ x = x' := by
  rcases List.append_eq_append_iff.mp h with ⟨a, h1, h2⟩ | ⟨a, h1, h2⟩
  · cases a with
    | nil => simp at h1 h2; exact ⟨h1.symm, h2⟩
    | cons b t =>
      simp at h2
      obtain ⟨rfl, h3⟩ := h2
      exact absurd (h3 ▸ hx) (not_isDyck_true hx')
  · cases a with
    | nil => simp at h1 h2; exact ⟨h1, h2.symm⟩
    | cons b t =>
      simp at h2
      obtain ⟨rfl, h3⟩ := h2
      exact absurd (h3 ▸ hx') (not_isDyck_true hx)

theorem exists_concat {l : List Bool} (h : l ≠ []) : ∃ a b, l = a ++ [b] :=
  ⟨l.dropLast, l.getLast h, (List.dropLast_append_getLast h).symm⟩

theorem tail_nil {a b r : List Bool} (ha : IsDyck a) (hne : a ≠ []) (hr : IsDyck r)
    (h : a ++ b = true :: (r ++ [false])) : b = [] := by
  by_contra hb
  cases a with
  | nil => exact hne rfl
  | cons c a1 =>
    simp only [List.cons_append, List.cons.injEq] at h
    obtain ⟨rfl, h⟩ := h
    obtain ⟨b1, l, rfl⟩ := exists_concat hb
    rw [← List.append_assoc] at h
    have h3 := List.append_inj' h rfl
    have hr' : IsDyck (a1 ++ b1) := by rw [h3.1]; exact hr
    have h4 := pre_le hr'
    have h5 := ha.1
    simp at h5
    omega

theorem head_nil {a b r : List Bool} (hb : IsDyck b) (hne : b ≠ []) (hr : IsDyck r)
    (h : a ++ b = true :: (r ++ [false])) : a = [] := by
  by_contra ha
  cases a with
  | nil => exact ha rfl
  | cons c a1 =>
    simp only [List.cons_append, List.cons.injEq] at h
    obtain ⟨rfl, h⟩ := h
    obtain ⟨b1, l, rfl⟩ := exists_concat hne
    rw [← List.append_assoc] at h
    have h3 := List.append_inj' h rfl
    have hl : l = false := by simpa using h3.2
    subst hl
    have hr' : IsDyck (a1 ++ b1) := by rw [h3.1]; exact hr
    have h4 := pre_le hr'
    have h5 := hr'.1
    have h6 := hb.1
    simp only [List.count_append] at h5 h6
    simp at h6
    omega

theorem step_length {w w' : List Bool} (h : Step w w') : w.length = w'.length + 2 := by
  obtain ⟨u, v, x, -, -, -, rfl, rfl⟩ := h
  simp
  omega

theorem rtg_length {a b : List Bool} (h : Relation.ReflTransGen Step a b) :
    a = b ∨ b.length + 2 ≤ a.length := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => left; rfl
  | head h1 _ ih =>
    right
    have := step_length h1
    rcases ih with rfl | ih <;> omega

def fA (u v x : List Bool) : List Bool :=
  [true, true, false] ++ u ++ [false] ++ v ++ [true] ++ x ++ [true, false, false]

def fB (x : List Bool) : List Bool := [true, false, true] ++ x ++ [true, false, false]

def fC (u : List Bool) : List Bool := [true, true, false] ++ u ++ [false, true, false]

def Good (w : List Bool) : Prop :=
  (∃ u v x, IsDyck u ∧ IsDyck v ∧ IsDyck x ∧ w = fA u v x) ∨
  (∃ x, IsDyck x ∧ w = fB x) ∨ (∃ u, IsDyck u ∧ w = fC u)

theorem isDyck_tf : IsDyck [true, false] := isDyck_wrap isDyck_nil

theorem good_of_steps {w w' w'' : List Bool} (h1 : Step w w') (h2 : Step w' w'')
    (h3 : OneExterior w'') : Good w := by
  obtain ⟨u, v, x, hu, hv, hx, rfl, hw'⟩ := h1
  obtain ⟨p, m, q, hp, hm, hq, hw'2, rfl⟩ := h2
  obtain ⟨r, hr, h3⟩ := h3
  have hp0 : p = [] := by
    by_contra hpne
    have := tail_nil hp hpne hr (b := [true] ++ m ++ [false] ++ q) (by simpa using h3)
    simp at this
  have hq0 : q = [] := by
    by_contra hqne
    have := head_nil hq hqne hr (a := p ++ [true] ++ m ++ [false]) (by simpa using h3)
    simp at this
  subst hp0 hq0
  have e : u ++ true :: (v ++ false :: x) = true :: false :: (m ++ [true, false]) := by
    have := hw'.symm.trans hw'2
    simpa using this
  cases u with
  | nil =>
    have e1 : v ++ false :: x = [] ++ false :: (m ++ [true, false]) := by simpa using e
    obtain ⟨rfl, rfl⟩ := prefix_unique hv isDyck_nil e1
    right; left
    exact ⟨m, hm, by simp [fB]⟩
  | cons c u1 =>
    simp only [List.cons_append, List.cons.injEq] at e
    obtain ⟨rfl, e⟩ := e
    cases u1 with
    | nil => exact absurd hu.1 (by simp)
    | cons c2 u' =>
      simp only [List.cons_append, List.cons.injEq] at e
      obtain ⟨rfl, e⟩ := e
      have hu' : IsDyck u' := isDyck_drop (a := [true, false]) hu isDyck_tf
      by_cases hx0 : x = []
      · subst hx0
        have e2 : (u' ++ true :: v) ++ [false] = (m ++ [true]) ++ [false] := by simpa using e
        have e3 : u' ++ true :: v = m ++ true :: [] := List.append_cancel_right e2
        obtain ⟨rfl, rfl⟩ := suffix_unique hv isDyck_nil e3
        right; right
        exact ⟨u', hu', by simp [fC]⟩
      · obtain ⟨x1, l, rfl⟩ := exists_concat hx0
        have e2 : (u' ++ true :: (v ++ false :: x1)) ++ [l] = (m ++ [true]) ++ [false] := by
          simpa using e
        obtain ⟨e3, e4⟩ := List.append_inj' e2 rfl
        have hl : l = false := by simpa using e4
        subst hl
        by_cases hx10 : x1 = []
        · subst hx10
          exact absurd hx.1 (by simp)
        · obtain ⟨x', l2, rfl⟩ := exists_concat hx10
          have e5 : (u' ++ true :: (v ++ false :: x')) ++ [l2] = m ++ [true] := by
            simpa using e3
          obtain ⟨-, e6⟩ := List.append_inj' e5 rfl
          have hl2 : l2 = true := by simpa using e6
          subst hl2
          have hx' : IsDyck x' :=
            isDyck_takeL (b := [true, false]) (by simpa using hx) isDyck_tf
          left
          exact ⟨u', v, x', hu', hv, hx', by simp [fA]⟩

theorem good_imp {w : List Bool} (h : Good w) :
    IsDyck w ∧ ∃ p, Relation.ReflTransGen Step w p ∧ OneExterior p ∧ p.length + 4 = w.length := by
  rcases h with ⟨u, v, x, hu, hv, hx, rfl⟩ | ⟨x, hx, rfl⟩ | ⟨u, hu, rfl⟩
  · have hm : IsDyck (u ++ [true] ++ v ++ [false] ++ x) := by
      have := isDyck_append (isDyck_append hu (isDyck_wrap hv)) hx
      simpa using this
    refine ⟨?_, [] ++ [true] ++ (u ++ [true] ++ v ++ [false] ++ x) ++ [false] ++ [], ?_,
      ⟨_, hm, by simp⟩, by simp [fA]; omega⟩
    · have := isDyck_append (isDyck_wrap (isDyck_append isDyck_tf hu))
        (isDyck_append hv (isDyck_wrap (isDyck_append hx isDyck_tf)))
      simpa [fA] using this
    · refine Relation.ReflTransGen.head (b := ([true, false] ++ u) ++ [true] ++ v ++ [false] ++
        (x ++ [true, false])) ?_ (Relation.ReflTransGen.single ?_)
      · exact ⟨[true, false] ++ u, v, x ++ [true, false], isDyck_append isDyck_tf hu, hv,
          isDyck_append hx isDyck_tf, by simp [fA], rfl⟩
      · exact ⟨[], u ++ [true] ++ v ++ [false] ++ x, [], isDyck_nil, hm, isDyck_nil,
          by simp, rfl⟩
  · refine ⟨?_, [] ++ [true] ++ x ++ [false] ++ [], ?_, ⟨_, hx, by simp⟩, by simp [fB]⟩
    · have := isDyck_append isDyck_tf (isDyck_wrap (isDyck_append hx isDyck_tf))
      simpa [fB] using this
    · refine Relation.ReflTransGen.head (b := [] ++ [true] ++ [] ++ [false] ++
        (x ++ [true, false])) ?_ (Relation.ReflTransGen.single ?_)
      · exact ⟨[], [], x ++ [true, false], isDyck_nil, isDyck_nil,
          isDyck_append hx isDyck_tf, by simp [fB], rfl⟩
      · exact ⟨[], x, [], isDyck_nil, hx, isDyck_nil, by simp, rfl⟩
  · refine ⟨?_, [] ++ [true] ++ u ++ [false] ++ [], ?_, ⟨_, hu, by simp⟩, by simp [fC]⟩
    · have := isDyck_append (isDyck_wrap (isDyck_append isDyck_tf hu)) isDyck_tf
      simpa [fC] using this
    · refine Relation.ReflTransGen.head (b := ([true, false] ++ u) ++ [true] ++ [] ++ [false] ++
        []) ?_ (Relation.ReflTransGen.single ?_)
      · exact ⟨[true, false] ++ u, [], [], isDyck_append isDyck_tf hu, isDyck_nil, isDyck_nil,
          by simp [fC], rfl⟩
      · exact ⟨[], u, [], isDyck_nil, hu, isDyck_nil, by simp, rfl⟩

theorem isDyck_length {l : List Bool} (h : IsDyck l) : l.length = 2 * l.count true := by
  have h1 := List.count_true_add_count_false l
  have h2 := h.1
  omega

def toB : DyckStep → Bool
  | DyckStep.U => true
  | DyckStep.D => false

def ofB : Bool → DyckStep
  | true => DyckStep.U
  | false => DyckStep.D

theorem toB_inj : Function.Injective toB := by
  intro a b h
  cases a <;> cases b <;> simp_all [toB]

theorem ofB_inj : Function.Injective ofB := by
  intro a b h
  cases a <;> cases b <;> simp_all [ofB]

theorem toB_ofB (b : Bool) : toB (ofB b) = b := by
  cases b <;> rfl

def enc (m : ℕ) (p : {p : DyckWord // p.semilength = m}) : List Bool := p.1.toList.map toB

theorem enc_inj (m : ℕ) : Function.Injective (enc m) := by
  intro p q h
  apply Subtype.ext
  apply DyckWord.ext
  exact List.map_injective_iff.mpr toB_inj h

def F (m : ℕ) : Finset (List Bool) := Finset.univ.image (enc m)

theorem card_F (m : ℕ) : (F m).card = catalan m := by
  rw [F, Finset.card_image_of_injective _ (enc_inj m), Finset.card_univ,
    DyckWord.card_dyckWord_semilength_eq_catalan]

theorem mem_F {m : ℕ} {l : List Bool} : l ∈ F m ↔ l.length = 2 * m ∧ IsDyck l := by
  simp only [F, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨p, hp⟩, rfl⟩
    refine ⟨?_, ?_, ?_⟩
    · simp [enc, ← hp]
    · show (p.toList.map toB).count (toB DyckStep.U) = (p.toList.map toB).count (toB DyckStep.D)
      rw [List.count_map_of_injective _ _ toB_inj, List.count_map_of_injective _ _ toB_inj]
      exact p.count_U_eq_count_D
    · intro i
      show ((p.toList.map toB).take i).count (toB DyckStep.D) ≤
        ((p.toList.map toB).take i).count (toB DyckStep.U)
      rw [← List.map_take, List.count_map_of_injective _ _ toB_inj,
        List.count_map_of_injective _ _ toB_inj]
      exact p.count_D_le_count_U i
  · rintro ⟨hl, h1, h2⟩
    have c1 : ∀ l : List Bool, (l.map ofB).count DyckStep.U = l.count true := fun l =>
      List.count_map_of_injective l ofB ofB_inj true
    have c2 : ∀ l : List Bool, (l.map ofB).count DyckStep.D = l.count false := fun l =>
      List.count_map_of_injective l ofB ofB_inj false
    refine ⟨⟨⟨l.map ofB, ?_, ?_⟩, ?_⟩, ?_⟩
    · rw [c1, c2]; exact h1
    · intro i
      rw [← List.map_take, c1, c2]
      exact h2 i
    · show (l.map ofB).count DyckStep.U = m
      rw [c1]
      have := isDyck_length ⟨h1, h2⟩
      omega
    · simp [enc, Function.comp_def, toB_ofB]

def G2 (l : ℕ) : Finset (List Bool × List Bool) :=
  (Finset.HasAntidiagonal.antidiagonal l).biUnion fun p => F p.1 ×ˢ F p.2

theorem mem_G2 {l : ℕ} {t : List Bool × List Bool} :
    t ∈ G2 l ↔ IsDyck t.1 ∧ IsDyck t.2 ∧ t.1.length + t.2.length = 2 * l := by
  simp only [G2, Finset.mem_biUnion, Finset.HasAntidiagonal.mem_antidiagonal, Finset.mem_product, mem_F]
  constructor
  · rintro ⟨⟨i, j⟩, hij, ⟨h1, h2⟩, h3, h4⟩
    simp only at hij h1 h3
    exact ⟨h2, h4, by omega⟩
  · rintro ⟨h1, h2, h3⟩
    have e1 := isDyck_length h1
    have e2 := isDyck_length h2
    exact ⟨(t.1.count true, t.2.count true), by simp only; omega, ⟨e1, h1⟩, e2, h2⟩

theorem card_G2 (l : ℕ) : (G2 l).card = catalan (l + 1) := by
  rw [G2, Finset.card_biUnion, catalan_succ']
  · simp [Finset.card_product, card_F]
  · intro p _ q _ hne
    rw [Function.onFun, Finset.disjoint_left]
    rintro ⟨a, b⟩ ha hb
    simp only [Finset.mem_product, mem_F] at ha hb
    apply hne
    ext <;> omega

def G3 (m : ℕ) : Finset (List Bool × List Bool × List Bool) :=
  (Finset.HasAntidiagonal.antidiagonal m).biUnion fun p => F p.1 ×ˢ G2 p.2

theorem mem_G3 {m : ℕ} {t : List Bool × List Bool × List Bool} :
    t ∈ G3 m ↔ IsDyck t.1 ∧ IsDyck t.2.1 ∧ IsDyck t.2.2 ∧
      t.1.length + t.2.1.length + t.2.2.length = 2 * m := by
  simp only [G3, Finset.mem_biUnion, Finset.HasAntidiagonal.mem_antidiagonal, Finset.mem_product, mem_F, mem_G2]
  constructor
  · rintro ⟨⟨i, j⟩, hij, ⟨h1, h2⟩, h3, h4, h5⟩
    simp only at hij h1 h5
    exact ⟨h2, h3, h4, by omega⟩
  · rintro ⟨h1, h2, h3, h4⟩
    have e1 := isDyck_length h1
    have e2 := isDyck_length h2
    have e3 := isDyck_length h3
    exact ⟨(t.1.count true, t.2.1.count true + t.2.2.count true), by simp only; omega,
      ⟨e1, h1⟩, h2, h3, by simp only; omega⟩

theorem card_G3 (m : ℕ) : (G3 m).card + catalan (m + 1) = catalan (m + 2) := by
  have h1 : (G3 m).card = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal m, catalan p.1 * catalan (p.2 + 1) := by
    rw [G3, Finset.card_biUnion]
    · simp [Finset.card_product, card_F, card_G2]
    · intro p _ q _ hne
      rw [Function.onFun, Finset.disjoint_left]
      rintro ⟨a, b, c⟩ ha hb
      simp only [Finset.mem_product, mem_F, mem_G2] at ha hb
      apply hne
      ext <;> omega
  rw [h1, catalan_succ' (m + 1), Finset.Nat.sum_antidiagonal_succ']
  simp
  omega

def GA : ℕ → Finset (List Bool × List Bool × List Bool)
  | 0 => ∅
  | m + 1 => G3 m

theorem mem_GA {k : ℕ} {t : List Bool × List Bool × List Bool} :
    t ∈ GA k ↔ IsDyck t.1 ∧ IsDyck t.2.1 ∧ IsDyck t.2.2 ∧
      t.1.length + t.2.1.length + t.2.2.length + 2 = 2 * k := by
  cases k with
  | zero => simp [GA]
  | succ m =>
    simp only [GA, mem_G3]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      exact ⟨h1, h2, h3, by omega⟩
    · rintro ⟨h1, h2, h3, h4⟩
      exact ⟨h1, h2, h3, by omega⟩

theorem card_GA (k : ℕ) : (GA k).card + catalan k = catalan (k + 1) := by
  cases k with
  | zero => simp [GA]
  | succ m => exact card_G3 m

def SF (k : ℕ) : Finset (List Bool) :=
  ((GA k).image fun t => fA t.1 t.2.1 t.2.2) ∪ (F k).image fB ∪ (F k).image fC

theorem set_eq (k : ℕ) :
    {w : List Bool | w.length = 2 * (k + 3) ∧ IsDyck w ∧
      ∃ p, Relation.ReflTransGen Step w p ∧ OneExterior p ∧ p.length = 2 * (k + 3 - 2)} =
      ↑(SF k) := by
  ext w
  simp only [Set.mem_ofPred_eq, SF, Finset.coe_union, Finset.coe_image, Set.mem_union,
    Set.mem_image, Finset.mem_coe, mem_GA, mem_F]
  constructor
  · rintro ⟨hlen, hw, p, hrtg, hp, hplen⟩
    have hgood : Good w := by
      rcases hrtg.cases_head with rfl | ⟨w1, s1, r1⟩
      · omega
      · have l1 := step_length s1
        rcases r1.cases_head with rfl | ⟨w2, s2, r2⟩
        · omega
        · have l2 := step_length s2
          rcases rtg_length r2 with rfl | h
          · exact good_of_steps s1 s2 hp
          · omega
    rcases hgood with ⟨u, v, x, hu, hv, hx, rfl⟩ | ⟨x, hx, rfl⟩ | ⟨u, hu, rfl⟩
    · left; left
      refine ⟨(u, v, x), ⟨hu, hv, hx, ?_⟩, rfl⟩
      simp [fA] at hlen
      simp only
      omega
    · left; right
      refine ⟨x, ⟨?_, hx⟩, rfl⟩
      simp [fB] at hlen
      omega
    · right
      refine ⟨u, ⟨?_, hu⟩, rfl⟩
      simp [fC] at hlen
      omega
  · intro h
    have hgood : Good w ∧ w.length = 2 * (k + 3) := by
      rcases h with (⟨⟨u, v, x⟩, ⟨hu, hv, hx, hl⟩, rfl⟩ | ⟨x, ⟨hl, hx⟩, rfl⟩) |
        ⟨u, ⟨hl, hu⟩, rfl⟩
      · refine ⟨Or.inl ⟨u, v, x, hu, hv, hx, rfl⟩, ?_⟩
        simp only at hl
        simp [fA]
        omega
      · exact ⟨Or.inr (Or.inl ⟨x, hx, rfl⟩), by simp [fB]; omega⟩
      · exact ⟨Or.inr (Or.inr ⟨u, hu, rfl⟩), by simp [fC]; omega⟩
    obtain ⟨hg, hlen⟩ := hgood
    obtain ⟨hw, p, hr, hp, hpl⟩ := good_imp hg
    exact ⟨hlen, hw, p, hr, hp, by omega⟩

theorem card_SF (k : ℕ) : (SF k).card = catalan (k + 1) + catalan k := by
  have hA : ((GA k).image fun t => fA t.1 t.2.1 t.2.2).card = (GA k).card := by
    apply Finset.card_image_of_injOn
    rintro ⟨u, v, x⟩ h1 ⟨u', v', x'⟩ h2 h
    simp only [Finset.mem_coe, mem_GA] at h1 h2
    simp only [fA] at h
    have e1 : u ++ false :: (v ++ true :: (x ++ [true, false, false])) =
        u' ++ false :: (v' ++ true :: (x' ++ [true, false, false])) := by simpa using h
    obtain ⟨rfl, e2⟩ := prefix_unique h1.1 h2.1 e1
    have e3 : (v ++ true :: x) ++ [true, false, false] =
        (v' ++ true :: x') ++ [true, false, false] := by simpa using e2
    obtain ⟨rfl, rfl⟩ := suffix_unique h1.2.2.1 h2.2.2.1 (List.append_cancel_right e3)
    rfl
  have hB : ((F k).image fB).card = (F k).card := by
    apply Finset.card_image_of_injective
    intro a b h
    simpa [fB] using h
  have hC : ((F k).image fC).card = (F k).card := by
    apply Finset.card_image_of_injective
    intro a b h
    simpa [fC] using h
  have dAB : Disjoint ((GA k).image fun t => fA t.1 t.2.1 t.2.2) ((F k).image fB) := by
    rw [Finset.disjoint_left]
    intro w h1 h2
    simp only [Finset.mem_image] at h1 h2
    obtain ⟨t, -, rfl⟩ := h1
    obtain ⟨x, -, h⟩ := h2
    simp [fA, fB] at h
  have dC : Disjoint (((GA k).image fun t => fA t.1 t.2.1 t.2.2) ∪ (F k).image fB)
      ((F k).image fC) := by
    rw [Finset.disjoint_union_left]
    constructor
    · rw [Finset.disjoint_left]
      intro w h1 h2
      simp only [Finset.mem_image] at h1 h2
      obtain ⟨t, -, rfl⟩ := h1
      obtain ⟨x, -, h⟩ := h2
      have h' : ([true, true, false] ++ x) ++ [false, true, false] =
          ([true, true, false] ++ t.1 ++ [false] ++ t.2.1 ++ [true] ++ t.2.2) ++
            [true, false, false] := by simpa [fA, fC] using h
      have := (List.append_inj' h' rfl).2
      simp at this
    · rw [Finset.disjoint_left]
      intro w h1 h2
      simp only [Finset.mem_image] at h1 h2
      obtain ⟨t, -, rfl⟩ := h1
      obtain ⟨x, -, h⟩ := h2
      simp [fB, fC] at h
  rw [SF, Finset.card_union_of_disjoint dC, Finset.card_union_of_disjoint dAB, hA, hB, hC,
    card_F]
  have := card_GA k
  omega

end A331499

theorem OMA.solution : type_of% @OMA.S_oeis_a331499.main := by
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
  unfold OMA.S_oeis_a331499.T
  rw [A331499.set_eq k, Set.ncard_coe_finset, A331499.card_SF]
  have e1 : k + 3 - 2 = k + 1 := by omega
  have e2 : k + 3 - 3 = k := by omega
  rw [e1, e2]
