import OMAStatements.S_mo_512461
import Mathlib

namespace MO512461
open Polynomial OMA.S_mo_512461

lemma key (p : ℝ[X]) : (∀ x : ℝ, 0 ≤ x → 0 ≤ p.eval x) ↔
    (0 ≤ p.eval 0 ∧ 0 ≤ p.leadingCoeff) ∧ badCriticalPoints p = ∅ := by
  constructor
  · intro h
    refine ⟨⟨h 0 le_rfl, ?_⟩, ?_⟩
    · by_contra hlc
      push_neg at hlc
      by_cases hd : p.natDegree = 0
      · have hp : p = C (p.coeff 0) := eq_C_of_natDegree_eq_zero hd
        have h0 := h 0 le_rfl
        rw [hp] at h0 hlc
        simp at h0 hlc
        linarith
      · have hdeg : 0 < p.degree := natDegree_pos_iff_degree_pos.mp (Nat.pos_of_ne_zero hd)
        have ht := p.tendsto_atBot_of_leadingCoeff_nonpos hdeg hlc.le
        obtain ⟨x, hx1, hx2⟩ :=
          ((ht.eventually (Filter.eventually_lt_atBot 0)).and (Filter.eventually_ge_atTop 0)).exists
        linarith [h x hx2]
    · rw [Finset.eq_empty_iff_forall_notMem]
      intro x hx
      unfold badCriticalPoints at hx
      simp only [Finset.mem_filter] at hx
      linarith [h x hx.2.1.le, hx.2.2]
  · rintro ⟨⟨h0, hlc⟩, hbad⟩ x0 hx0
    by_contra hneg
    push_neg at hneg
    have hp0 : p ≠ 0 := by
      rintro rfl
      simp at hneg
    have hx0' : 0 < x0 := lt_of_le_of_ne hx0 (by rintro rfl; linarith)
    have hd : p.natDegree ≠ 0 := by
      intro hd
      have hp : p = C (p.coeff 0) := eq_C_of_natDegree_eq_zero hd
      rw [hp] at h0 hneg
      simp at h0 hneg
      linarith
    have hdeg : 0 < p.degree := natDegree_pos_iff_degree_pos.mp (Nat.pos_of_ne_zero hd)
    have ht := p.tendsto_atTop_of_leadingCoeff_nonneg hdeg hlc
    obtain ⟨R, hR1, hR2⟩ :=
      ((ht.eventually (Filter.eventually_gt_atTop 0)).and (Filter.eventually_gt_atTop x0)).exists
    obtain ⟨c, hc, hmin⟩ := isCompact_Icc.exists_isMinOn
      (Set.nonempty_Icc.mpr (show (0 : ℝ) ≤ R by linarith))
      (p.continuous.continuousOn (s := Set.Icc 0 R))
    have hcx : p.eval c ≤ p.eval x0 := hmin ⟨hx0, hR2.le⟩
    have hc0 : c ≠ 0 := by
      rintro rfl
      linarith
    have hcR : c ≠ R := by
      rintro rfl
      linarith
    have hcI : c ∈ Set.Ioo 0 R :=
      ⟨lt_of_le_of_ne hc.1 (Ne.symm hc0), lt_of_le_of_ne hc.2 hcR⟩
    have hloc : IsLocalMin (fun x => p.eval x) c := hmin.isLocalMin (Icc_mem_nhds hcI.1 hcI.2)
    have hder : p.derivative.eval c = 0 := by
      have h1 := hloc.deriv_eq_zero
      rwa [Polynomial.deriv] at h1
    have hdne : p.derivative ≠ 0 := fun h => hd (natDegree_eq_zero_of_derivative_eq_zero h)
    have hmem : c ∈ badCriticalPoints p := by
      unfold badCriticalPoints
      simp only [Finset.mem_filter, Multiset.mem_toFinset, mem_roots hdne, IsRoot.def]
      exact ⟨hder, hcI.1, by linarith⟩
    rw [hbad] at hmem
    simp at hmem

end MO512461

open Polynomial OMA.S_mo_512461 in
theorem OMA.solution : type_of% @OMA.S_mo_512461.main := by
  intro n
  classical
  have hL : {p : ℝ[X] | p ∈ family n ∧ ∀ x : ℝ, 0 ≤ x → 0 ≤ p.eval x} =
      ↑((family n).filter (fun p => ∀ x : ℝ, 0 ≤ x → 0 ≤ p.eval x)) := by
    ext p
    simp
  rw [hL, Set.ncard_coe_finset]
  have hR : ∑ p ∈ endpointCandidates n, 0 ^ (badCriticalPoints p).card =
      ((endpointCandidates n).filter (fun p => badCriticalPoints p = ∅)).card := by
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases h : badCriticalPoints p = ∅
    · simp [h]
    · have hc : (badCriticalPoints p).card ≠ 0 := by rwa [Ne, Finset.card_eq_zero]
      simp [h, hc]
  rw [hR]
  congr 1
  ext p
  unfold endpointCandidates
  simp only [Finset.mem_filter]
  rw [MO512461.key p]
  tauto
