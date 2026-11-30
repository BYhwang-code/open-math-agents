import OMAStatements.S_mo_433241
import Mathlib

namespace OMA.Mo433241

open Set Filter Topology

/-- A point at which a nonzero continuous linear functional attains its maximum over a set
is not an interior point of that set. -/
theorem not_mem_interior_of_max {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : Set E} {x : E} (f : E →L[ℝ] ℝ) (hf : f ≠ 0) (hmax : ∀ y ∈ T, f y ≤ f x) :
    x ∉ interior T := by
  intro hx
  obtain ⟨v, hv⟩ : ∃ v, f v ≠ 0 := by
    by_contra h
    exact hf (ContinuousLinearMap.ext fun v => by simpa using not_not.mp (not_exists.mp h v))
  set w : E := (f v) • v with hw
  have hfw : 0 < f w := by
    have : f w = f v * f v := by simp [hw]
    rw [this]
    exact mul_self_pos.mpr hv
  have hcont : Continuous fun t : ℝ => x + t • w := by fun_prop
  have h0 : (fun t : ℝ => x + t • w) 0 ∈ interior T := by simpa using hx
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), x + t • w ∈ interior T :=
    hcont.continuousAt.eventually (isOpen_interior.mem_nhds h0)
  have hev' : ∀ᶠ t in 𝓝[>] (0 : ℝ), x + t • w ∈ interior T ∧ 0 < t :=
    (hev.filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin
  obtain ⟨t, ht, htpos⟩ := hev'.exists
  have h1 := hmax _ (interior_subset ht)
  have h2 : f (x + t • w) = f x + t * f w := by simp
  rw [h2] at h1
  have : 0 < t * f w := mul_pos htpos hfw
  linarith

theorem P_imp_R {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {S K : Set E}
    (hK : Convex ℝ K) (hint : (interior K).Nonempty) (hS : S ⊆ frontier K) :
    ∀ x ∈ S, ∃ f : E →L[ℝ] ℝ, f ≠ 0 ∧ ∀ y ∈ S, f y ≤ f x := by
  intro x hx
  have hxn : x ∉ interior K := (hS hx).2
  obtain ⟨f, hf⟩ := geometric_hahn_banach_open_point hK.interior isOpen_interior hxn
  refine ⟨f, ?_, ?_⟩
  · rintro rfl
    obtain ⟨a, ha⟩ := hint
    have := hf a ha
    simp at this
  · intro y hy
    have hy' : y ∈ closure (interior K) := by
      rw [hK.closure_interior_eq_closure_of_nonempty_interior hint]
      exact (hS hy).1
    have hclosed : IsClosed {z : E | f z ≤ f x} :=
      isClosed_le f.continuous continuous_const
    have hsub : interior K ⊆ {z : E | f z ≤ f x} := fun a ha => (hf a ha).le
    exact closure_minimal hsub hclosed hy'

theorem R_imp_Q {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Set E}
    (hR : ∀ x ∈ S, ∃ f : E →L[ℝ] ℝ, f ≠ 0 ∧ ∀ y ∈ S, f y ≤ f x) :
    S ⊆ frontier (convexHull ℝ S) := by
  intro x hx
  obtain ⟨f, hf0, hf⟩ := hR x hx
  refine ⟨subset_closure (subset_convexHull ℝ S hx), ?_⟩
  refine not_mem_interior_of_max f hf0 ?_
  have hconv : Convex ℝ {z : E | f z ≤ f x} := convex_halfSpace_le f.isLinear (f x)
  exact fun y hy => convexHull_min (fun z hz => hf z hz) hconv hy

theorem Q_imp_P {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {S : Set E} (hne : S.Nonempty) (hQ : S ⊆ frontier (convexHull ℝ S)) :
    ∃ K : Set E, Convex ℝ K ∧ (interior K).Nonempty ∧ S ⊆ frontier K := by
  by_cases h : (interior (convexHull ℝ S)).Nonempty
  · exact ⟨convexHull ℝ S, convex_convexHull ℝ S, h, hQ⟩
  · rw [interior_convexHull_nonempty_iff_affineSpan_eq_top,
      AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nonempty ℝ E E hne] at h
    obtain ⟨g, hg0, hg⟩ :=
      Submodule.exists_dual_map_eq_bot_of_lt_top (lt_top_iff_ne_top.mpr h) inferInstance
    obtain ⟨x0, hx0⟩ := hne
    have hconst : ∀ y ∈ S, g y = g x0 := by
      intro y hy
      have hmem : g (y - x0) ∈ (vectorSpan ℝ S).map g :=
        Submodule.mem_map_of_mem (vsub_mem_vectorSpan ℝ hy hx0)
      rw [hg, Submodule.mem_bot, map_sub, sub_eq_zero] at hmem
      exact hmem
    set G : E →L[ℝ] ℝ := LinearMap.toContinuousLinearMap g with hG
    have hGg : ∀ y, G y = g y := fun y => rfl
    have hG0 : G ≠ 0 := by
      intro h0
      apply hg0
      ext y
      have := congrArg (fun F : E →L[ℝ] ℝ => F y) h0
      simpa [hGg] using this
    obtain ⟨v, hv⟩ : ∃ v, G v ≠ 0 := by
      by_contra hcon
      exact hG0 (ContinuousLinearMap.ext fun v => by simpa using not_not.mp (not_exists.mp hcon v))
    refine ⟨{y : E | G y ≤ G x0}, convex_halfSpace_le G.isLinear (G x0), ?_, ?_⟩
    · have hsub : {y : E | G y < G x0} ⊆ interior {y : E | G y ≤ G x0} :=
        lt_subset_interior_le G.continuous continuous_const
      refine ⟨x0 - (G v) • v, hsub ?_⟩
      have hpos : 0 < G v * G v := mul_self_pos.mpr hv
      have : G (x0 - (G v) • v) = G x0 - G v * G v := by simp
      show G (x0 - (G v) • v) < G x0
      rw [this]
      linarith
    · intro x hx
      have hxe : G x = G x0 := by rw [hGg, hGg]; exact hconst x hx
      refine ⟨subset_closure (show G x ≤ G x0 from hxe.le), ?_⟩
      refine not_mem_interior_of_max G hG0 ?_
      intro y hy
      rw [hxe]
      exact hy

end OMA.Mo433241

theorem OMA.solution : type_of% @OMA.S_mo_433241.main := by
  intro n γ S P
  have hne : S.Nonempty := Set.range_nonempty γ
  have hPR : P → ∀ x ∈ S, ∃ f : (Fin n → ℝ) →L[ℝ] ℝ, f ≠ 0 ∧ ∀ y ∈ S, f y ≤ f x := by
    rintro ⟨K, hK, hint, hS⟩
    exact OMA.Mo433241.P_imp_R hK hint hS
  have hRQ : (∀ x ∈ S, ∃ f : (Fin n → ℝ) →L[ℝ] ℝ, f ≠ 0 ∧ ∀ y ∈ S, f y ≤ f x) →
      S ⊆ frontier (convexHull ℝ S) := OMA.Mo433241.R_imp_Q
  have hQP : S ⊆ frontier (convexHull ℝ S) → P := OMA.Mo433241.Q_imp_P hne
  exact ⟨⟨fun h => hRQ (hPR h), hQP⟩, ⟨hPR, fun h => hQP (hRQ h)⟩⟩
