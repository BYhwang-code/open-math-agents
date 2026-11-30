import OMAStatements.S_mo_326838
import Mathlib

/-!
Refutation of the Sion minimax variant for closed, bounded, convex, non-compact sets.

Model: `F = ℕ →ᵇ ℝ` (bounded real sequences, sup norm), `E = F →L[ℝ] ℝ` (its normed dual),
`f L y = L y`.
`u n` is the indicator of `{k | k ≤ n}`, `e m` is evaluation at `m`, so `e m (u n) = 1` when
`m ≤ n` and `0` otherwise.
`X` is the closed convex hull of the `e m`, `Y` is the closed convex hull of the `u n`.
Every `L ∈ X` has some `u n` with `2/3 < L (u n)`, every `y ∈ Y` has some `e m` with
`e m y < 1/3`, hence `2/3 ≤ inf sup` and `sup inf ≤ 1/3`.

The argument is first carried out for an arbitrary real normed space `F` with sequences
`u : ℕ → F` and `e : ℕ → F →L[ℝ] ℝ` of norm at most one such that
`e m (u n) = if m ≤ n then 1 else 0`, and then specialised.
-/

open Filter Topology

namespace OMA.Mo326838

section Generic

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The closed convex hull of the functionals `e m`. -/
def X (e : ℕ → F →L[ℝ] ℝ) : Set (F →L[ℝ] ℝ) := closure (convexHull ℝ (Set.range e))

/-- The closed convex hull of the vectors `u n`. -/
def Y (u : ℕ → F) : Set F := closure (convexHull ℝ (Set.range u))

theorem convex_X (e : ℕ → F →L[ℝ] ℝ) : Convex ℝ (X e) := (convex_convexHull ℝ _).closure

theorem convex_Y (u : ℕ → F) : Convex ℝ (Y u) := (convex_convexHull ℝ _).closure

theorem isClosed_X (e : ℕ → F →L[ℝ] ℝ) : IsClosed (X e) := isClosed_closure

theorem isClosed_Y (u : ℕ → F) : IsClosed (Y u) := isClosed_closure

theorem e_mem_X (e : ℕ → F →L[ℝ] ℝ) (m : ℕ) : e m ∈ X e :=
  subset_closure (subset_convexHull ℝ _ ⟨m, rfl⟩)

theorem u_mem_Y (u : ℕ → F) (n : ℕ) : u n ∈ Y u :=
  subset_closure (subset_convexHull ℝ _ ⟨n, rfl⟩)

/-- The closed convex hull of a sequence of norm at most one is von Neumann bounded. -/
theorem bounded_hull {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] (v : ℕ → G)
    (hv : ∀ n, ‖v n‖ ≤ 1) :
    Bornology.IsVonNBounded ℝ (closure (convexHull ℝ (Set.range v))) := by
  rw [NormedSpace.isVonNBounded_iff]
  refine Metric.isBounded_closedBall.subset (closure_minimal (convexHull_min ?_
    (convex_closedBall (0 : G) 1)) Metric.isClosed_closedBall)
  rintro _ ⟨n, rfl⟩
  simpa using hv n

theorem bounded_X (e : ℕ → F →L[ℝ] ℝ) (he : ∀ m, ‖e m‖ ≤ 1) :
    Bornology.IsVonNBounded ℝ (X e) := bounded_hull e he

theorem bounded_Y (u : ℕ → F) (hu : ∀ n, ‖u n‖ ≤ 1) :
    Bornology.IsVonNBounded ℝ (Y u) := bounded_hull u hu

/-- A set containing a sequence whose terms are at mutual distance at least one is not
compact. -/
theorem not_compact_of_sep {α : Type} [PseudoMetricSpace α] (s : Set α) (x : ℕ → α)
    (hx : ∀ n, x n ∈ s) (hsep : ∀ m n, m < n → 1 ≤ dist (x m) (x n)) : ¬ IsCompact s := by
  intro hs
  obtain ⟨a, -, φ, hφ, hlim⟩ := hs.tendsto_subseq hx
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hlim.cauchySeq 1 one_pos
  have h1 := hN N le_rfl (N + 1) (Nat.le_succ N)
  have h2 := hsep (φ N) (φ (N + 1)) (hφ (Nat.lt_succ_self N))
  simp only [Function.comp] at h1
  linarith

variable (u : ℕ → F) (e : ℕ → F →L[ℝ] ℝ)

theorem sep_e (hu : ∀ n, ‖u n‖ ≤ 1)
    (heu : ∀ m n, e m (u n) = if m ≤ n then (1 : ℝ) else 0) (m k : ℕ) (hmk : m < k) :
    1 ≤ dist (e m) (e k) := by
  rw [dist_eq_norm (e m) (e k)]
  have h1 : ‖(e m - e k) (u m)‖ ≤ ‖e m - e k‖ * ‖u m‖ := (e m - e k).le_opNorm _
  have h2 : (e m - e k) (u m) = 1 := by
    rw [_root_.sub_apply, heu, heu, if_pos le_rfl, if_neg (by omega), sub_zero]
  rw [h2, norm_one] at h1
  nlinarith [hu m, norm_nonneg (e m - e k), norm_nonneg (u m)]

theorem sep_u (he : ∀ m, ‖e m‖ ≤ 1)
    (heu : ∀ m n, e m (u n) = if m ≤ n then (1 : ℝ) else 0) (n k : ℕ) (hnk : n < k) :
    1 ≤ dist (u n) (u k) := by
  rw [dist_eq_norm (u n) (u k)]
  have h1 : ‖e k (u n - u k)‖ ≤ ‖e k‖ * ‖u n - u k‖ := (e k).le_opNorm _
  have h2 : e k (u n - u k) = -1 := by
    rw [map_sub, heu, heu, if_neg (by omega), if_pos le_rfl, zero_sub]
  rw [h2, norm_neg, norm_one] at h1
  nlinarith [he k, norm_nonneg (e k), norm_nonneg (u n - u k)]

theorem not_compact_X (hu : ∀ n, ‖u n‖ ≤ 1)
    (heu : ∀ m n, e m (u n) = if m ≤ n then (1 : ℝ) else 0) : ¬ IsCompact (X e) :=
  not_compact_of_sep (X e) e (e_mem_X e) (sep_e u e hu heu)

theorem not_compact_Y (he : ∀ m, ‖e m‖ ≤ 1)
    (heu : ∀ m n, e m (u n) = if m ≤ n then (1 : ℝ) else 0) : ¬ IsCompact (Y u) :=
  not_compact_of_sep (Y u) u (u_mem_Y u) (sep_u u e he heu)

/-- Every element of `X` takes a value above `2/3` at some `u n`. -/
theorem exists_large (hu : ∀ n, ‖u n‖ ≤ 1)
    (heu : ∀ m n, e m (u n) = if m ≤ n then (1 : ℝ) else 0)
    (L : F →L[ℝ] ℝ) (hL : L ∈ X e) : ∃ n, (2 / 3 : ℝ) < L (u n) := by
  obtain ⟨M, hM, hd⟩ := Metric.mem_closure_iff.1 hL (1 / 3) (by norm_num)
  have hM' : M ∈ {M : F →L[ℝ] ℝ | ∃ N, ∀ n, N ≤ n → M (u n) = 1} := by
    refine convexHull_min ?_ ?_ hM
    · rintro _ ⟨m, rfl⟩
      exact ⟨m, fun n hn => by rw [heu, if_pos hn]⟩
    · rintro M₁ ⟨N₁, h₁⟩ M₂ ⟨N₂, h₂⟩ a b _ _ hab
      refine ⟨max N₁ N₂, fun n hn => ?_⟩
      rw [_root_.add_apply, _root_.smul_apply,
        _root_.smul_apply, h₁ n (le_trans (le_max_left _ _) hn),
        h₂ n (le_trans (le_max_right _ _) hn), smul_eq_mul, smul_eq_mul, mul_one, mul_one, hab]
  obtain ⟨N, hN⟩ := hM'
  refine ⟨N, ?_⟩
  rw [dist_eq_norm L M] at hd
  have h1 : ‖(L - M) (u N)‖ ≤ ‖L - M‖ * ‖u N‖ := (L - M).le_opNorm _
  rw [_root_.sub_apply, hN N le_rfl, Real.norm_eq_abs] at h1
  have h2 := (abs_le.1 h1).1
  nlinarith [hu N, norm_nonneg (L - M), norm_nonneg (u N)]

/-- Every element of `Y` takes a value below `1/3` under some `e m`. -/
theorem exists_small (he : ∀ m, ‖e m‖ ≤ 1)
    (heu : ∀ m n, e m (u n) = if m ≤ n then (1 : ℝ) else 0)
    (y : F) (hy : y ∈ Y u) : ∃ m, e m y < (1 / 3 : ℝ) := by
  obtain ⟨z, hz, hd⟩ := Metric.mem_closure_iff.1 hy (1 / 3) (by norm_num)
  have hz' : z ∈ {z : F | ∃ N, ∀ m, N ≤ m → e m z = 0} := by
    refine convexHull_min ?_ ?_ hz
    · rintro _ ⟨n, rfl⟩
      exact ⟨n + 1, fun m hm => by rw [heu, if_neg (by omega)]⟩
    · rintro z₁ ⟨N₁, h₁⟩ z₂ ⟨N₂, h₂⟩ a b _ _ _
      refine ⟨max N₁ N₂, fun m hm => ?_⟩
      rw [map_add, map_smul, map_smul, h₁ m (le_trans (le_max_left _ _) hm),
        h₂ m (le_trans (le_max_right _ _) hm), smul_zero, smul_zero, add_zero]
  obtain ⟨N, hN⟩ := hz'
  refine ⟨N, ?_⟩
  rw [dist_eq_norm y z] at hd
  have h1 : ‖e N (y - z)‖ ≤ ‖e N‖ * ‖y - z‖ := (e N).le_opNorm _
  rw [map_sub, hN N le_rfl, sub_zero, Real.norm_eq_abs] at h1
  have h2 := (abs_le.1 h1).2
  nlinarith [he N, norm_nonneg (e N), norm_nonneg (y - z)]

/-- The minimax equality fails for `X e`, `Y u` and the evaluation pairing. -/
theorem minimax_fails (hu : ∀ n, ‖u n‖ ≤ 1) (he : ∀ m, ‖e m‖ ≤ 1)
    (heu : ∀ m n, e m (u n) = if m ≤ n then (1 : ℝ) else 0) :
    (⨅ x : X e, ⨆ y : Y u, ((((x : F →L[ℝ] ℝ) (y : F) : ℝ)) : EReal)) ≠
      ⨆ y : Y u, ⨅ x : X e, ((((x : F →L[ℝ] ℝ) (y : F) : ℝ)) : EReal) := by
  intro key
  have hlow : (((2 / 3 : ℝ) : ℝ) : EReal) ≤
      ⨅ x : X e, ⨆ y : Y u, ((((x : F →L[ℝ] ℝ) (y : F) : ℝ)) : EReal) := by
    refine le_iInf (fun x => ?_)
    obtain ⟨n, hn⟩ := exists_large u e hu heu x.1 x.2
    exact le_iSup_of_le ⟨u n, u_mem_Y u n⟩ (EReal.coe_le_coe_iff.2 hn.le)
  have hupp : (⨆ y : Y u, ⨅ x : X e, ((((x : F →L[ℝ] ℝ) (y : F) : ℝ)) : EReal)) ≤
      (((1 / 3 : ℝ) : ℝ) : EReal) := by
    refine iSup_le (fun y => ?_)
    obtain ⟨m, hm⟩ := exists_small u e he heu y.1 y.2
    exact iInf_le_of_le ⟨e m, e_mem_X e m⟩ (EReal.coe_le_coe_iff.2 hm.le)
  have hcontra : (((2 / 3 : ℝ) : ℝ) : EReal) ≤ (((1 / 3 : ℝ) : ℝ) : EReal) :=
    hlow.trans (key.le.trans hupp)
  rw [EReal.coe_le_coe_iff] at hcontra
  norm_num at hcontra

/-- The claim is refuted as soon as some real normed space carries such sequences. -/
theorem refute (hu : ∀ n, ‖u n‖ ≤ 1) (he : ∀ m, ‖e m‖ ≤ 1)
    (heu : ∀ m n, e m (u n) = if m ≤ n then (1 : ℝ) else 0) :
    ¬ (∀ (E F : Type)
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul ℝ E]
    [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] [IsTopologicalAddGroup F]
    [ContinuousSMul ℝ F]
    (X : Set E) (Y : Set F),
    Convex ℝ X → Convex ℝ Y → IsClosed X → IsClosed Y →
    Bornology.IsVonNBounded ℝ X → Bornology.IsVonNBounded ℝ Y →
    ¬ IsCompact X → ¬ IsCompact Y →
    ∀ f : X → Y → ℝ,
      (∀ x : X, Continuous (f x) ∧ ∃ L : F →ₗ[ℝ] ℝ, ∀ y : Y, f x y = L (y : F)) →
      (∀ y : Y, Continuous (fun x : X => f x y) ∧ ∃ L : E →ₗ[ℝ] ℝ, ∀ x : X, f x y = L (x : E)) →
      (⨅ x : X, ⨆ y : Y, ((f x y : ℝ) : EReal)) = ⨆ y : Y, ⨅ x : X, ((f x y : ℝ) : EReal)) := by
  intro h
  refine minimax_fails u e hu he heu ?_
  exact h (F →L[ℝ] ℝ) F (X e) (Y u) (convex_X e) (convex_Y u) (isClosed_X e) (isClosed_Y u)
    (bounded_X e he) (bounded_Y u hu) (not_compact_X u e hu heu) (not_compact_Y u e he heu)
    (fun L y => (L : F →L[ℝ] ℝ) (y : F))
    (fun L => ⟨(L : F →L[ℝ] ℝ).continuous.comp continuous_subtype_val,
      ⟨((L : F →L[ℝ] ℝ) : F →ₗ[ℝ] ℝ), fun _ => rfl⟩⟩)
    (fun y => ⟨(ContinuousLinearMap.apply ℝ ℝ (y : F)).continuous.comp continuous_subtype_val,
      ⟨((ContinuousLinearMap.apply ℝ ℝ (y : F) : (F →L[ℝ] ℝ) →L[ℝ] ℝ) :
        (F →L[ℝ] ℝ) →ₗ[ℝ] ℝ), fun _ => rfl⟩⟩)

end Generic

/-- The indicator of `{k | k ≤ n}` as a bounded sequence. -/
noncomputable def ind (n : ℕ) : BoundedContinuousFunction ℕ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroupDiscrete
    (fun k : ℕ => if k ≤ n then (1 : ℝ) else 0) 1
    (fun k => by split_ifs <;> simp)

/-- Evaluation of a bounded sequence at `m`. -/
noncomputable def ev (m : ℕ) : BoundedContinuousFunction ℕ ℝ →L[ℝ] ℝ :=
  BoundedContinuousFunction.evalCLM ℝ m

theorem ev_apply (m : ℕ) (y : BoundedContinuousFunction ℕ ℝ) : ev m y = y m := rfl

theorem ind_apply (n k : ℕ) : ind n k = if k ≤ n then (1 : ℝ) else 0 := rfl

theorem ev_ind (m n : ℕ) : ev m (ind n) = if m ≤ n then (1 : ℝ) else 0 := rfl

theorem norm_ind (n : ℕ) : ‖ind n‖ ≤ 1 := by
  rw [BoundedContinuousFunction.norm_le zero_le_one]
  intro k
  rw [ind_apply]
  split_ifs <;> simp

theorem norm_ev (m : ℕ) : ‖ev m‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun y => ?_)
  rw [one_mul, ev_apply]
  exact y.norm_coe_le_norm m

end OMA.Mo326838

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_326838.main) :=
  OMA.Mo326838.refute OMA.Mo326838.ind OMA.Mo326838.ev OMA.Mo326838.norm_ind
    OMA.Mo326838.norm_ev OMA.Mo326838.ev_ind
