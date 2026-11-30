import OMAStatements.S_mo_355521
import Mathlib

namespace MO355521

open OMA.S_mo_355521

/-- The order on `X` induced by a rank function: `x ≤ y` iff `x = y` or `r x < r y`. -/
abbrev rankPO {X : Type} (r : X → ℕ) : PartialOrder X where
  le x y := x = y ∨ r x < r y
  le_refl x := Or.inl rfl
  le_trans x y z h1 h2 := by
    rcases h1 with rfl | h1
    · exact h2
    · rcases h2 with rfl | h2
      · exact Or.inr h1
      · exact Or.inr (lt_trans h1 h2)
  le_antisymm x y h1 h2 := by
    rcases h1 with h1 | h1
    · exact h1
    · rcases h2 with h2 | h2
      · exact h2.symm
      · exact absurd (lt_trans h1 h2) (lt_irrefl _)

/-- `a, b ≤ c`. -/
inductive P1 : Type
  | a | b | c
  deriving DecidableEq

instance : Finite P1 :=
  Finite.of_surjective (fun i : Fin 3 => match i with
    | 0 => P1.a
    | 1 => P1.b
    | 2 => P1.c) (by
      intro x
      cases x
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩)

def P1.rk : P1 → ℕ
  | .a => 0
  | .b => 0
  | .c => 1

instance : PartialOrder P1 := rankPO P1.rk

theorem P1.le_iff (x y : P1) : x ≤ y ↔ x = y ∨ x.rk < y.rk := Iff.rfl

/-- `a, b ≤ s ≤ u1, u2`. -/
inductive P2 : Type
  | a | b | s | u1 | u2
  deriving DecidableEq

instance : Finite P2 :=
  Finite.of_surjective (fun i : Fin 5 => match i with
    | 0 => P2.a
    | 1 => P2.b
    | 2 => P2.s
    | 3 => P2.u1
    | 4 => P2.u2) (by
      intro x
      cases x
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨3, rfl⟩
      · exact ⟨4, rfl⟩)

def P2.rk : P2 → ℕ
  | .a => 0
  | .b => 0
  | .s => 1
  | .u1 => 2
  | .u2 => 2

instance : PartialOrder P2 := rankPO P2.rk

theorem P2.le_iff (x y : P2) : x ≤ y ↔ x = y ∨ x.rk < y.rk := Iff.rfl

/-- Every pair has an upper bound. -/
def UB2 (L : Type) [PartialOrder L] : Prop := ∀ a b : L, ∃ c, a ≤ c ∧ b ≤ c

/-- Any two upper bounds of a pair have an upper bound of the pair below both. -/
def Interp (L : Type) [PartialOrder L] : Prop :=
  ∀ a b u1 u2 : L, a ≤ u1 → b ≤ u1 → a ≤ u2 → b ≤ u2 →
    ∃ s, a ≤ s ∧ b ≤ s ∧ s ≤ u1 ∧ s ≤ u2

/-- Every pair has a least upper bound (unfolded). -/
def HasJoins (L : Type) [PartialOrder L] : Prop :=
  ∀ a b : L, ∃ s, a ≤ s ∧ b ≤ s ∧ ∀ u, a ≤ u → b ≤ u → s ≤ u

theorem rl_E0 (L : Type) [PartialOrder L] :
    HasRightLifting L (OrderEmbedding.subtype (fun _ : Unit => False)) ↔ Nonempty L := by
  constructor
  · intro h
    obtain ⟨g, -⟩ := h ⟨fun x => x.2.elim, fun x => x.2.elim⟩
    exact ⟨g ()⟩
  · rintro ⟨l⟩ f
    exact ⟨⟨fun _ => l, fun _ _ _ => le_rfl⟩, fun x => x.2.elim⟩

theorem rl_E1 (L : Type) [PartialOrder L] :
    HasRightLifting L (OrderEmbedding.subtype (fun x : P1 => x ≠ P1.c)) ↔ UB2 L := by
  constructor
  · intro h p q
    have hmono : Monotone (fun x : {x : P1 // x ≠ P1.c} =>
        match x.1 with
        | .a => p
        | .b => q
        | .c => p) := by
      rintro ⟨x, hx⟩ ⟨y, hy⟩ hxy
      have hxy' : x = y ∨ x.rk < y.rk := hxy
      cases x <;> cases y <;>
        first
          | exact absurd rfl hx
          | exact absurd rfl hy
          | simp_all [P1.rk]
    obtain ⟨g, hg⟩ := h ⟨_, hmono⟩
    refine ⟨g P1.c, ?_, ?_⟩
    · have h1 : g P1.a = _ := hg ⟨P1.a, by decide⟩
      have h2 : g P1.a ≤ g P1.c := g.monotone (Or.inr (by decide))
      exact (le_of_eq h1.symm).trans h2
    · have h1 : g P1.b = _ := hg ⟨P1.b, by decide⟩
      have h2 : g P1.b ≤ g P1.c := g.monotone (Or.inr (by decide))
      exact (le_of_eq h1.symm).trans h2
  · intro h f
    obtain ⟨c, hac, hbc⟩ := h (f ⟨P1.a, by decide⟩) (f ⟨P1.b, by decide⟩)
    have hmono : Monotone (fun x : P1 =>
        match x with
        | .a => f ⟨P1.a, by decide⟩
        | .b => f ⟨P1.b, by decide⟩
        | .c => c) := by
      intro x y hxy
      have hxy' : x = y ∨ x.rk < y.rk := hxy
      cases x <;> cases y <;> simp_all [P1.rk]
    refine ⟨⟨_, hmono⟩, ?_⟩
    rintro ⟨x, hx⟩
    cases x
    · rfl
    · rfl
    · exact absurd rfl hx

theorem rl_E2 (L : Type) [PartialOrder L] :
    HasRightLifting L (OrderEmbedding.subtype (fun x : P2 => x ≠ P2.s)) ↔ Interp L := by
  constructor
  · intro h p q v1 v2 h1 h2 h3 h4
    have hmono : Monotone (fun x : {x : P2 // x ≠ P2.s} =>
        match x.1 with
        | .a => p
        | .b => q
        | .s => p
        | .u1 => v1
        | .u2 => v2) := by
      rintro ⟨x, hx⟩ ⟨y, hy⟩ hxy
      have hxy' : x = y ∨ x.rk < y.rk := hxy
      cases x <;> cases y <;>
        first
          | exact absurd rfl hx
          | exact absurd rfl hy
          | simp_all [P2.rk]
    obtain ⟨g, hg⟩ := h ⟨_, hmono⟩
    refine ⟨g P2.s, ?_, ?_, ?_, ?_⟩
    · have e1 : g P2.a = _ := hg ⟨P2.a, by decide⟩
      have e2 : g P2.a ≤ g P2.s := g.monotone (Or.inr (by decide))
      exact (le_of_eq e1.symm).trans e2
    · have e1 : g P2.b = _ := hg ⟨P2.b, by decide⟩
      have e2 : g P2.b ≤ g P2.s := g.monotone (Or.inr (by decide))
      exact (le_of_eq e1.symm).trans e2
    · have e1 : g P2.u1 = _ := hg ⟨P2.u1, by decide⟩
      have e2 : g P2.s ≤ g P2.u1 := g.monotone (Or.inr (by decide))
      exact e2.trans (le_of_eq e1)
    · have e1 : g P2.u2 = _ := hg ⟨P2.u2, by decide⟩
      have e2 : g P2.s ≤ g P2.u2 := g.monotone (Or.inr (by decide))
      exact e2.trans (le_of_eq e1)
  · intro h f
    have m (x y : {x : P2 // x ≠ P2.s}) (hxy : x.1.rk < y.1.rk) : f x ≤ f y :=
      f.monotone (Or.inr hxy)
    obtain ⟨s, hs1, hs2, hs3, hs4⟩ := h (f ⟨P2.a, by decide⟩) (f ⟨P2.b, by decide⟩)
      (f ⟨P2.u1, by decide⟩) (f ⟨P2.u2, by decide⟩)
      (m _ _ (by decide)) (m _ _ (by decide)) (m _ _ (by decide)) (m _ _ (by decide))
    have hmono : Monotone (fun x : P2 =>
        match x with
        | .a => f ⟨P2.a, by decide⟩
        | .b => f ⟨P2.b, by decide⟩
        | .s => s
        | .u1 => f ⟨P2.u1, by decide⟩
        | .u2 => f ⟨P2.u2, by decide⟩) := by
      intro x y hxy
      have hxy' : x = y ∨ x.rk < y.rk := hxy
      cases x <;> cases y <;> simp_all [P2.rk]
    refine ⟨⟨_, hmono⟩, ?_⟩
    rintro ⟨x, hx⟩
    cases x
    · rfl
    · rfl
    · exact absurd rfl hx
    · rfl
    · rfl

theorem rl_dual {A B : Type} [PartialOrder A] [PartialOrder B] (e : A ↪o B)
    (L : Type) [PartialOrder L] :
    HasRightLifting L e.dual ↔ HasRightLifting Lᵒᵈ e := by
  constructor
  · intro h f
    obtain ⟨g, hg⟩ := h ⟨fun a : Aᵒᵈ => OrderDual.ofDual (f (OrderDual.ofDual a)),
      fun x y hxy => f.monotone hxy⟩
    exact ⟨⟨fun b : B => OrderDual.toDual (g (OrderDual.toDual b)),
      fun x y hxy => g.monotone hxy⟩, fun a => hg a⟩
  · intro h f
    obtain ⟨g, hg⟩ := h ⟨fun a : A => OrderDual.toDual (f (OrderDual.toDual a)),
      fun x y hxy => f.monotone hxy⟩
    exact ⟨⟨fun b : Bᵒᵈ => OrderDual.ofDual (g (OrderDual.ofDual b)),
      fun x y hxy => g.monotone hxy⟩, fun a => hg a⟩

theorem hasJoins_iff (L : Type) [Finite L] [PartialOrder L] :
    HasJoins L ↔ UB2 L ∧ Interp L := by
  constructor
  · intro h
    refine ⟨fun a b => ?_, fun a b u1 u2 h1 h2 h3 h4 => ?_⟩
    · obtain ⟨s, hs1, hs2, -⟩ := h a b
      exact ⟨s, hs1, hs2⟩
    · obtain ⟨s, hs1, hs2, hs3⟩ := h a b
      exact ⟨s, hs1, hs2, hs3 u1 h1 h2, hs3 u2 h3 h4⟩
  · rintro ⟨hU, hI⟩ a b
    have hne : ({u : L | a ≤ u ∧ b ≤ u}).Nonempty := hU a b
    obtain ⟨s, hs, hmin⟩ := (Set.toFinite {u : L | a ≤ u ∧ b ≤ u}).exists_minimal hne
    refine ⟨s, hs.1, hs.2, fun u hau hbu => ?_⟩
    obtain ⟨t, hat, hbt, hts, htu⟩ := hI a b s u hs.1 hs.2 hau hbu
    exact le_trans (hmin (show t ∈ {u : L | a ≤ u ∧ b ≤ u} from ⟨hat, hbt⟩) hts) htu

theorem isLatticePoset_iff (L : Type) [PartialOrder L] :
    IsLatticePoset L ↔ Nonempty L ∧ HasJoins L ∧ HasJoins Lᵒᵈ := by
  constructor
  · rintro ⟨hne, h⟩
    refine ⟨hne, fun a b => ?_, fun a b => ?_⟩
    · obtain ⟨s, hs⟩ := (h a b).1
      exact ⟨s, hs.1 (by simp), hs.1 (by simp),
        fun u hau hbu => hs.2 (by rintro x (rfl | rfl) <;> assumption)⟩
    · obtain ⟨m, hm⟩ := (h (OrderDual.ofDual a) (OrderDual.ofDual b)).2
      have m1 : OrderDual.ofDual a ∈ ({OrderDual.ofDual a, OrderDual.ofDual b} : Set L) :=
        Set.mem_insert _ _
      have m2 : OrderDual.ofDual b ∈ ({OrderDual.ofDual a, OrderDual.ofDual b} : Set L) :=
        Set.mem_insert_of_mem _ (Set.mem_singleton _)
      have l1 : m ≤ OrderDual.ofDual a := hm.1 m1
      have l2 : m ≤ OrderDual.ofDual b := hm.1 m2
      refine ⟨OrderDual.toDual m, l1, l2, fun u hau hbu => ?_⟩
      have l3 : OrderDual.ofDual u ≤ m := hm.2 (by
        rintro x (rfl | rfl)
        · exact hau
        · exact hbu)
      exact l3
  · rintro ⟨hne, hJ, hM⟩
    refine ⟨hne, fun a b => ⟨?_, ?_⟩⟩
    · obtain ⟨s, hs1, hs2, hs3⟩ := hJ a b
      refine ⟨s, ?_, fun u hu => hs3 u (hu (by simp)) (hu (by simp))⟩
      rintro x (rfl | rfl) <;> assumption
    · obtain ⟨s, hs1, hs2, hs3⟩ := hM (OrderDual.toDual a) (OrderDual.toDual b)
      have m1 : a ∈ ({a, b} : Set L) := Set.mem_insert _ _
      have m2 : b ∈ ({a, b} : Set L) := Set.mem_insert_of_mem _ (Set.mem_singleton _)
      refine ⟨OrderDual.ofDual s, ?_, fun u hu => ?_⟩
      · rintro x (rfl | rfl)
        · exact hs1
        · exact hs2
      · have l1 : u ≤ a := hu m1
        have l2 : u ≤ b := hu m2
        exact hs3 (OrderDual.toDual u) l1 l2

/-- A bundled order embedding between finite posets. -/
structure Emb where
  A : Type
  B : Type
  [finA : Finite A]
  [finB : Finite B]
  [poA : PartialOrder A]
  [poB : PartialOrder B]
  e : A ↪o B

def Emb.RL (E : Emb) (L : Type) [PartialOrder L] : Prop :=
  @HasRightLifting L _ E.A E.B E.poA E.poB E.e

def E0 : Emb := { A := _, B := _, e := OrderEmbedding.subtype (fun _ : Unit => False) }
def E1 : Emb := { A := _, B := _, e := OrderEmbedding.subtype (fun x : P1 => x ≠ P1.c) }
def E2 : Emb := { A := _, B := _, e := OrderEmbedding.subtype (fun x : P2 => x ≠ P2.s) }
def E1d : Emb :=
  { A := _, B := _, e := (OrderEmbedding.subtype (fun x : P1 => x ≠ P1.c)).dual }
def E2d : Emb :=
  { A := _, B := _, e := (OrderEmbedding.subtype (fun x : P2 => x ≠ P2.s)).dual }

def F : Fin 5 → Emb := ![E0, E1, E2, E1d, E2d]

theorem key (L : Type) [Finite L] [PartialOrder L] :
    IsLatticePoset L ↔ ∀ i, (F i).RL L := by
  have h0 : E0.RL L ↔ Nonempty L := rl_E0 L
  have h1 : E1.RL L ↔ UB2 L := rl_E1 L
  have h2 : E2.RL L ↔ Interp L := rl_E2 L
  have h3 : E1d.RL L ↔ UB2 Lᵒᵈ := (rl_dual _ L).trans (rl_E1 Lᵒᵈ)
  have h4 : E2d.RL L ↔ Interp Lᵒᵈ := (rl_dual _ L).trans (rl_E2 Lᵒᵈ)
  rw [isLatticePoset_iff, hasJoins_iff, hasJoins_iff]
  constructor
  · rintro ⟨hne, ⟨hU, hI⟩, ⟨hU', hI'⟩⟩ i
    fin_cases i
    · exact h0.2 hne
    · exact h1.2 hU
    · exact h2.2 hI
    · exact h3.2 hU'
    · exact h4.2 hI'
  · intro h
    exact ⟨h0.1 (h 0), ⟨h1.1 (h 1), h2.1 (h 2)⟩, ⟨h3.1 (h 3), h4.1 (h 4)⟩⟩

end MO355521

theorem OMA.solution : type_of% @OMA.S_mo_355521.main := by
  refine ⟨5, fun i => (MO355521.F i).A, fun i => (MO355521.F i).B,
    fun i => (MO355521.F i).finA, fun i => (MO355521.F i).finB,
    fun i => (MO355521.F i).poA, fun i => (MO355521.F i).poB,
    fun i => (MO355521.F i).e, ?_⟩
  intro L _ _
  exact MO355521.key L
