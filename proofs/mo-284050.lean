import OMAStatements.S_mo_284050
import Mathlib

namespace MO284050

/-- Per-vertex linear algebra: from an automorphism `φ` of `X × Z` (with `X` finite-dimensional)
we build an automorphism `θ` of `X` of the form `α + β ∘ κ`, where `α`, `β` are the blocks of `φ`
into `X` and `κ` factors through the block `γ : X → Z`. -/
theorem key {K X Z : Type} [Field K] [AddCommGroup X] [Module K X] [FiniteDimensional K X]
    [AddCommGroup Z] [Module K Z] (φ : (X × Z) ≃ₗ[K] (X × Z)) :
    ∃ θ : X ≃ₗ[K] X, ∃ κ : X →ₗ[K] Z,
      (∀ x, θ x = (φ (x, 0)).1 + (φ (0, κ x)).1) ∧ (∀ x, (φ (x, 0)).2 = 0 → κ x = 0) := by
  let α : X →ₗ[K] X := LinearMap.fst K X Z ∘ₗ φ.toLinearMap ∘ₗ LinearMap.inl K X Z
  let β : Z →ₗ[K] X := LinearMap.fst K X Z ∘ₗ φ.toLinearMap ∘ₗ LinearMap.inr K X Z
  let γ : X →ₗ[K] Z := LinearMap.snd K X Z ∘ₗ φ.toLinearMap ∘ₗ LinearMap.inl K X Z
  have hα : ∀ x, α x = (φ (x, 0)).1 := fun x => rfl
  have hβ : ∀ z, β z = (φ (0, z)).1 := fun z => rfl
  have hγ : ∀ x, γ x = (φ (x, 0)).2 := fun x => rfl
  let R : Submodule K X := LinearMap.range α
  let Kα : Submodule K X := LinearMap.ker α
  let π : X →ₗ[K] (X ⧸ R) := R.mkQ
  -- `γ` is injective on `ker α`
  have hinj : LinearMap.ker (γ ∘ₗ Kα.subtype) = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro x hx
    have h1 : α (x : X) = 0 := x.2
    have h2 : γ (x : X) = 0 := hx
    have h3 : φ ((x : X), 0) = 0 := by
      apply Prod.ext
      · simpa [hα] using h1
      · simpa [hγ] using h2
    have h4 : ((x : X), (0 : Z)) = 0 := by
      have := φ.injective (h3.trans (map_zero φ).symm)
      exact this
    have h5 : (x : X) = 0 := congrArg Prod.fst h4
    exact Subtype.ext h5
  obtain ⟨lam, hlam⟩ := LinearMap.exists_leftInverse_of_injective _ hinj
  have hlam' : ∀ x : Kα, lam (γ (x : X)) = x := fun x => LinearMap.congr_fun hlam x
  -- `π ∘ β` is surjective
  have hsurj : LinearMap.range (π ∘ₗ β) = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro q
    obtain ⟨y, rfl⟩ := R.mkQ_surjective q
    obtain ⟨⟨x, z⟩, hxz⟩ := φ.surjective (y, 0)
    refine ⟨z, ?_⟩
    have h1 : α x + β z = y := by
      have h2 : (φ ((x, 0) + (0, z))).1 = y := by
        have h3 : ((x, 0) + (0, z) : X × Z) = (x, z) := by simp
        rw [h3, hxz]
      rw [map_add] at h2
      exact h2
    have h4 : π (α x) = 0 := by
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact LinearMap.mem_range_self α x
    have h5 : π (α x + β z) = π (β z) := by rw [map_add, h4, zero_add]
    rw [LinearMap.comp_apply, ← h5, h1]
  obtain ⟨sig, hsig⟩ := LinearMap.exists_rightInverse_of_surjective _ hsurj
  have hsig' : ∀ q, π (β (sig q)) = q := fun q => LinearMap.congr_fun hsig q
  -- dimension count
  have hfin : Module.finrank K Kα = Module.finrank K (X ⧸ R) := by
    have h1 := R.finrank_quotient_add_finrank
    have h2 := LinearMap.finrank_range_add_finrank_ker α
    change Module.finrank K R + Module.finrank K Kα = Module.finrank K X at h2
    omega
  let iota : Kα ≃ₗ[K] (X ⧸ R) := LinearEquiv.ofFinrankEq _ _ hfin
  let κ : X →ₗ[K] Z := sig ∘ₗ iota.toLinearMap ∘ₗ lam ∘ₗ γ
  have hκ : ∀ x, κ x = sig (iota (lam (γ x))) := fun x => rfl
  let θ0 : X →ₗ[K] X := α + β ∘ₗ κ
  have hθ0 : ∀ x, θ0 x = α x + β (κ x) := fun x => rfl
  have hθinj : Function.Injective θ0 := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    rw [hθ0] at hx
    have h1 : π (α x) = 0 := by
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact LinearMap.mem_range_self α x
    have h2 : π (α x + β (κ x)) = 0 := by rw [hx, map_zero]
    rw [map_add, h1, zero_add, hκ, hsig'] at h2
    have h3 : lam (γ x) = 0 := by
      have := iota.injective (h2.trans (map_zero iota).symm)
      exact this
    have h4 : κ x = 0 := by rw [hκ, h3, map_zero, map_zero]
    have h5 : α x = 0 := by
      rw [h4, map_zero, add_zero] at hx
      exact hx
    have h6 : lam (γ ((⟨x, h5⟩ : Kα) : X)) = ⟨x, h5⟩ := hlam' ⟨x, h5⟩
    have h7 : (⟨x, h5⟩ : Kα) = 0 := by
      rw [← h6]
      exact h3
    exact congrArg Subtype.val h7
  refine ⟨LinearEquiv.ofInjectiveEndo θ0 hθinj, κ, ?_, ?_⟩
  · intro x
    rfl
  · intro x hx
    have h1 : γ x = 0 := hx
    rw [hκ, h1, map_zero, map_zero, map_zero]

end MO284050

theorem OMA.solution : type_of% @OMA.S_mo_284050.main := by
  intro K _ V A s t d e _ M N hφ
  obtain ⟨φ, hφ⟩ := hφ
  choose θ κ h1 h2 using fun v => MO284050.key (φ v)
  refine ⟨θ, ?_⟩
  intro a m
  have e0 := hφ a (m, 0)
  have e0a : (φ (t a) (M a m, 0)).1 = N a (φ (s a) (m, 0)).1 := congrArg Prod.fst e0
  have e0b : (φ (t a) (M a m, 0)).2 = 0 := congrArg Prod.snd e0
  have e1 := hφ a (0, κ (s a) m)
  have e1a : N a (φ (s a) (0, κ (s a) m)).1 = 0 := by
    have h3 : (φ (t a) (M a 0, 0)).1 = N a (φ (s a) (0, κ (s a) m)).1 := congrArg Prod.fst e1
    rw [← h3, map_zero]
    have h4 : ((0, 0) : (Fin (d (t a)) → K) × (Fin (e (t a) - d (t a)) → K)) = 0 := rfl
    rw [h4, map_zero]
    rfl
  rw [h1, h1, h2 (t a) (M a m) e0b, map_add, e1a, add_zero, e0a]
  have h4 : ((0, 0) : (Fin (d (t a)) → K) × (Fin (e (t a) - d (t a)) → K)) = 0 := rfl
  rw [h4, map_zero]
  simp
