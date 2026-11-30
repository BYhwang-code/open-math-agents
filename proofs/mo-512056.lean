import OMAStatements.S_mo_512056
import Mathlib

namespace MO512056

open OMA.S_mo_512056

theorem minor_iff (K I : Type) [Field K] (a b : I →₀ ℕ) :
    minor K I a b ↔ ∀ i, a i ≤ b i := by
  constructor
  · rintro ⟨c, ⟨q, hq⟩, ⟨e, he⟩⟩ i
    have h1 := LinearMap.finrank_le_finrank_of_surjective (hq i)
    have h2 := LinearMap.finrank_le_finrank_of_injective (he i)
    simp only [Module.finrank_fin_fun] at h1 h2
    exact h1.trans h2
  · intro h
    refine ⟨a, ⟨fun i => LinearMap.id, fun i => Function.surjective_id⟩,
      ⟨fun i => Function.ExtendByZero.linearMap K (Fin.castLE (h i)), fun i => ?_⟩⟩
    intro x y hxy
    exact Function.extend_injective (Fin.castLE_injective (h i)) 0 hxy

theorem minor_eq_le (K I : Type) [Field K] :
    minor K I = fun a b : I →₀ ℕ => a ≤ b := by
  funext a b
  exact propext (minor_iff K I a b)

theorem wqo_iff (K I : Type) [Field K] :
    WellQuasiOrdered (minor K I) ↔ Finite I := by
  rw [minor_eq_le]
  constructor
  · intro h
    by_contra hI
    have : Infinite I := not_finite_iff_infinite.mp hI
    obtain ⟨m, n, hmn, hle⟩ := h fun n => Finsupp.single (Infinite.natEmbedding I n) 1
    have h1 := hle (Infinite.natEmbedding I m)
    have hne : Infinite.natEmbedding I n ≠ Infinite.natEmbedding I m := fun hEq =>
      (Nat.ne_of_lt hmn) ((Infinite.natEmbedding I).injective hEq).symm
    simp [hne] at h1
  · intro hI
    exact wellQuasiOrdered_le

end MO512056

theorem OMA.solution : type_of% @OMA.S_mo_512056.main := by
  intro K I _
  exact ⟨MO512056.minor_iff K I, MO512056.wqo_iff K I⟩
