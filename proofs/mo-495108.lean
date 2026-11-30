import OMAStatements.S_mo_495108
import Mathlib

namespace MO495108

open scoped Topology ContDiff

/-- An analytic map all of whose iterated derivatives vanish at `0` vanishes near `0`. -/
theorem eventually_eq_zero_of_iteratedFDeriv {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] (g : E → F) (hg : AnalyticAt ℝ g 0)
    (hz : ∀ k : ℕ, iteratedFDeriv ℝ k g 0 = 0) : ∀ᶠ y in 𝓝 (0 : E), g y = 0 := by
  obtain ⟨p, r, hp⟩ := hg
  have hball : Metric.eball (0 : E) r ∈ 𝓝 (0 : E) := Metric.eball_mem_nhds _ hp.r_pos
  filter_upwards [hball] with y hy
  have hs := hp.hasSum_iteratedFDeriv hy
  simp only [hz, zero_apply, smul_zero, zero_add] at hs
  exact hs.unique hasSum_zero

end MO495108

theorem OMA.solution : type_of% @OMA.S_mo_495108.main := by
  intro n N f _ L u e d hu hfd hd han hz
  have hr := MO495108.eventually_eq_zero_of_iteratedFDeriv _ han hz
  have hstrict : HasStrictFDerivAt u (e : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) 0 := by
    have h := (hu.contDiffAt (x := 0)).hasStrictFDerivAt (by simp)
    rw [hfd] at h
    exact h
  refine ⟨{y | OMA.S_mo_495108.residual f L u d y = 0} ∩
      (hstrict.toOpenPartialHomeomorph u).source,
    Filter.inter_mem hr ((hstrict.toOpenPartialHomeomorph u).open_source.mem_nhds
      hstrict.mem_toOpenPartialHomeomorph_source), ?_⟩
  rintro x ⟨hx, hxs⟩ y ⟨hy, hys⟩ hxy
  apply (hstrict.toOpenPartialHomeomorph u).injOn hxs hys
  change u x = u y
  have hx' : L (f x) = fun i => u x i ^ d i := sub_eq_zero.mp hx
  have hy' : L (f y) = fun i => u y i ^ d i := sub_eq_zero.mp hy
  funext i
  have h := congrFun (hx'.symm.trans ((congrArg L hxy).trans hy')) i
  exact (hd i).strictMono_pow.injective h
