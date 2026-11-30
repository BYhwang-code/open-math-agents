import OMAStatements.S_mo_250201
import Mathlib

namespace MO250201

open Finset

/-- Every target vector is attained, given one- and two-coordinate prescriptions. -/
theorem exists_point {L : Type*} [Lattice L] {n : ℕ} (f : Fin (n + 1) → LatticeHom L ℝ)
    (h1 : ∀ i, Function.Surjective (f i))
    (h2 : ∀ i j, i ≠ j → ∀ a b : ℝ, ∃ x, f i x = a ∧ f j x = b)
    (t : Fin (n + 1) → ℝ) : ∃ x, ∀ k, f k x = t k := by
  cases n with
  | zero =>
    obtain ⟨x, hx⟩ := h1 0 (t 0)
    refine ⟨x, fun k => ?_⟩
    have hk : k = 0 := Fin.fin_one_eq_zero k
    rw [hk, hx]
  | succ m =>
    obtain ⟨x0, -⟩ := h1 0 0
    have hex : ∀ i j, ∃ x, i ≠ j → (f i x = t i ∧ f j x = t j) := by
      intro i j
      by_cases hij : i = j
      · exact ⟨x0, fun h => absurd hij h⟩
      · obtain ⟨x, hx⟩ := h2 i j hij (t i) (t j)
        exact ⟨x, fun _ => hx⟩
    choose x hx using hex
    have hne : ∀ i : Fin (m + 1 + 1), (univ.erase i).Nonempty := by
      intro i
      obtain ⟨j, hj⟩ := exists_ne i
      exact ⟨j, mem_erase.mpr ⟨hj, mem_univ j⟩⟩
    let y : Fin (m + 1 + 1) → L := fun i => (univ.erase i).inf' (hne i) (fun j => x i j)
    have hy : ∀ k i, f k (y i) = (univ.erase i).inf' (hne i) (fun j => f k (x i j)) := by
      intro k i
      exact map_finset_inf' (f k) (hne i) (fun j => x i j)
    refine ⟨univ.sup' univ_nonempty y, fun k => ?_⟩
    have hz : f k (univ.sup' univ_nonempty y) = univ.sup' univ_nonempty (fun i => f k (y i)) :=
      map_finset_sup' (f k) univ_nonempty y
    rw [hz]
    apply le_antisymm
    · apply Finset.sup'_le
      intro i _
      rw [hy]
      by_cases hik : i = k
      · subst hik
        obtain ⟨j, hj⟩ := hne i
        exact Finset.inf'_le_of_le _ hj (hx i j (ne_of_mem_erase hj).symm).1.le
      · have hk : k ∈ univ.erase i := mem_erase.mpr ⟨fun h => hik h.symm, mem_univ k⟩
        exact Finset.inf'_le_of_le _ hk (hx i k hik).2.le
    · refine Finset.le_sup'_of_le _ (mem_univ k) ?_
      rw [hy]
      apply Finset.le_inf'
      intro j hj
      exact (hx k j (ne_of_mem_erase hj).symm).1.ge

end MO250201

theorem OMA.solution : type_of% @OMA.S_mo_250201.main := by
  intro L _
  constructor
  · rintro ⟨n, ⟨e⟩⟩
    refine ⟨n, fun i =>
      { toFun := fun x => e x i
        map_sup' := fun a b => by rw [OrderIso.map_sup, Pi.sup_apply]
        map_inf' := fun a b => by rw [OrderIso.map_inf, Pi.inf_apply] }, ?_, ?_, ?_⟩
    · intro a b hab
      exact e.injective hab
    · intro i a
      exact ⟨e.symm (fun _ => a), by simp⟩
    · intro i j hij a b
      refine ⟨e.symm (Function.update (fun _ => a) j b), ?_, ?_⟩
      · simp [Function.update_of_ne hij]
      · simp
  · rintro ⟨n, f, hinj, h1, h2⟩
    have hsurj : Function.Surjective (fun (x : L) (i : Fin (n + 1)) => f i x) := by
      intro t
      obtain ⟨x, hx⟩ := MO250201.exists_point f h1 h2 t
      exact ⟨x, funext hx⟩
    refine ⟨n, ⟨{ toEquiv := Equiv.ofBijective _ ⟨hinj, hsurj⟩, map_rel_iff' := ?_ }⟩⟩
    intro a b
    constructor
    · intro h
      have h' : ∀ i, f i a ≤ f i b := h
      have : (fun i => f i (a ⊓ b)) = fun i => f i a := by
        funext i
        rw [map_inf]
        exact inf_eq_left.mpr (h' i)
      exact inf_eq_left.mp (hinj this)
    · intro h i
      exact OrderHomClass.mono (f i) h
