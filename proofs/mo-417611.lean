import OMAStatements.S_mo_417611
import Mathlib

open Finset

namespace OMA.Sol417611

open OMA.S_mo_417611

/-- For a fixed choice `c`, the sum over assignments factorises over edges. -/
lemma key {E V α : Type*} [Fintype E] [DecidableEq E] [Fintype V] [Fintype α]
    (w φ : α → ℚ) (c : V → E) :
    ∑ x : E → α, (∏ e, w (x e)) * ∏ v, φ (x (c v)) =
      ∏ e, ∑ a, w a * φ a ^ (Finset.univ.filter (fun v => c v = e)).card := by
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [← Finset.prod_fiberwise Finset.univ c (fun v => φ (x (c v))), ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl (fun e _ => ?_)
  congr 1
  rw [← Finset.prod_const]
  refine Finset.prod_congr rfl (fun v hv => ?_)
  rw [(Finset.mem_filter.mp hv).2]

lemma general {E V α : Type*} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
    [Fintype α] {I : V → Type*} [∀ v, Fintype (I v)] (ι : ∀ v, I v → E) (w φ : α → ℚ) :
    ∑ x : E → α, (∏ e, w (x e)) * ∏ v, ∑ i : I v, φ (x (ι v i)) =
      ∑ c : ∀ v, I v, ∏ e, ∑ a,
        w a * φ a ^ (Finset.univ.filter (fun v => ι v (c v) = e)).card := by
  calc ∑ x : E → α, (∏ e, w (x e)) * ∏ v, ∑ i : I v, φ (x (ι v i))
      = ∑ x : E → α, ∑ c : ∀ v, I v, (∏ e, w (x e)) * ∏ v, φ (x (ι v (c v))) := by
        refine Finset.sum_congr rfl (fun x _ => ?_)
        rw [Fintype.prod_sum, Finset.mul_sum]
    _ = ∑ c : ∀ v, I v, ∑ x : E → α, (∏ e, w (x e)) * ∏ v, φ (x (ι v (c v))) :=
        Finset.sum_comm
    _ = _ := Finset.sum_congr rfl (fun c _ => key w φ (fun v => ι v (c v)))

lemma sum_one (r : ℕ) : ∑ t : Fin r, ((t.val : ℚ) + 1) = (r : ℚ) * (r + 1) / 2 := by
  induction r with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]
    push_cast
    ring

lemma sum_two (r : ℕ) :
    ∑ t : Fin r, ((t.val : ℚ) + 1) ^ 2 = (r : ℚ) * (r + 1) * (2 * r + 1) / 6 := by
  induction r with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]
    push_cast
    ring

lemma node_ne (r : ℕ) : node r ≠ 0 := by
  unfold node
  have : (0 : ℚ) ≤ (r : ℚ) := Nat.cast_nonneg r
  positivity

lemma moment (r k : ℕ) (hk : k ≤ 2) :
    ∑ t : Fin r, (1 : ℚ) * ((t.val : ℚ) + 1) ^ k =
      ∑ b : Bool, (if b then weight r else (r : ℚ) - weight r) *
        (if b then node r else 0) ^ k := by
  have hn := node_ne r
  have hw : weight r * node r = (r : ℚ) * (r + 1) / 2 := by
    unfold weight
    field_simp
  rw [Fintype.sum_bool]
  interval_cases k
  · simp
  · simp only [one_mul, pow_one, if_true]
    rw [sum_one, hw]
    simp
  · simp only [one_mul]
    rw [sum_two]
    simp only [if_true]
    have : weight r * node r ^ 2 = (weight r * node r) * node r := by ring
    simp [this, hw]
    unfold node
    ring

lemma card_fiber {d : ℕ} (c : ∀ v : Fin d, Incident v) (e : Edge d) :
    (Finset.univ.filter (fun v => (c v).val = e)).card ≤ 2 := by
  have hsub : Finset.univ.filter (fun v => (c v).val = e) ⊆ {e.val.1, e.val.2} := by
    intro v hv
    have h := (Finset.mem_filter.mp hv).2
    have hp := (c v).property
    rw [h] at hp
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases hp with hp | hp
    · exact Or.inl hp.symm
    · exact Or.inr hp.symm
  exact (Finset.card_le_card hsub).trans Finset.card_le_two

end OMA.Sol417611

open OMA.S_mo_417611 OMA.Sol417611 in
theorem OMA.solution : type_of% @OMA.S_mo_417611.main := by
  intro d r
  have h1 := general (E := Edge d) (V := Fin d) (α := Fin r) (I := fun v => Incident v)
    (fun v i => i.val) (fun _ => (1 : ℚ)) (fun t => (t.val : ℚ) + 1)
  have h2 := general (E := Edge d) (V := Fin d) (α := Bool) (I := fun v => Incident v)
    (fun v i => i.val) (fun b => if b then weight r else (r : ℚ) - weight r)
    (fun b => if b then node r else 0)
  simp only [Finset.prod_const_one, one_mul] at h1
  rw [h1, h2]
  refine Finset.sum_congr rfl (fun c _ => ?_)
  refine Finset.prod_congr rfl (fun e _ => ?_)
  have := moment r _ (card_fiber c e)
  simpa only [one_mul] using this
