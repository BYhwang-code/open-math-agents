import OMAStatements.S_mo_432310
import Mathlib

/-!
Counterexample to cancellation of finitely generated cancellative commutative monoids.

`M = {(a, n) ∈ ℤ × ℕ : a % 5 ≤ n}` and `N = {(a, n) ∈ ℤ × ℕ : (3 * a) % 5 ≤ n}`, `T = ℤ`.
The map `((a, n), b) ↦ ((2 * a + 5 * b, n), a + 3 * b)` is an isomorphism `M × ℤ ≃+ N × ℤ`
(the matrix `[[2, 5], [1, 3]]` has determinant one), but `M` and `N` are not isomorphic.
-/

namespace MO432310

/-- The monoid `M`. -/
def MS : AddSubmonoid (ℤ × ℕ) where
  carrier := {p | p.1 % 5 ≤ (p.2 : ℤ)}
  zero_mem' := by simp
  add_mem' := by
    rintro ⟨a, n⟩ ⟨b, m⟩ ha hb
    simp only [Set.mem_ofPred_eq, Prod.mk_add_mk] at *
    push_cast
    omega

/-- The monoid `N`. -/
def NS : AddSubmonoid (ℤ × ℕ) where
  carrier := {p | (3 * p.1) % 5 ≤ (p.2 : ℤ)}
  zero_mem' := by simp
  add_mem' := by
    rintro ⟨a, n⟩ ⟨b, m⟩ ha hb
    simp only [Set.mem_ofPred_eq, Prod.mk_add_mk] at *
    push_cast
    omega

instance : AddCancelCommMonoid MS :=
  { (inferInstance : AddCommMonoid MS) with
    add_left_cancel := fun _ _ _ h => add_left_cancel h }

instance : AddCancelCommMonoid NS :=
  { (inferInstance : AddCommMonoid NS) with
    add_left_cancel := fun _ _ _ h => add_left_cancel h }

theorem mem_MS (p : ℤ × ℕ) : p ∈ MS ↔ p.1 % 5 ≤ (p.2 : ℤ) := Iff.rfl

theorem mem_NS (p : ℤ × ℕ) : p ∈ NS ↔ (3 * p.1) % 5 ≤ (p.2 : ℤ) := Iff.rfl

/-- A surjection from a free-ish monoid onto `M`. -/
def phiM : ℕ × ℕ × ℤ →+ MS where
  toFun t := ⟨((t.1 : ℤ) + 5 * t.2.2, t.1 + t.2.1), by
    rw [mem_MS]
    push_cast
    omega⟩
  map_zero' := by
    apply Subtype.ext
    simp
  map_add' s t := by
    apply Subtype.ext
    apply Prod.ext
    · simp only [Prod.fst_add, Prod.snd_add, AddSubmonoid.coe_add]
      push_cast
      ring
    · simp only [Prod.fst_add, Prod.snd_add, AddSubmonoid.coe_add]
      ring

theorem phiM_surj : Function.Surjective phiM := by
  rintro ⟨⟨a, n⟩, h⟩
  rw [mem_MS] at h
  simp only at h
  refine ⟨((a % 5).toNat, n - (a % 5).toNat, a / 5), ?_⟩
  apply Subtype.ext
  apply Prod.ext
  · show (((a % 5).toNat : ℕ) : ℤ) + 5 * (a / 5) = a
    omega
  · show (a % 5).toNat + (n - (a % 5).toNat) = n
    omega

/-- A surjection from a free-ish monoid onto `N`. -/
def phiN : ℕ × ℕ × ℤ →+ NS where
  toFun t := ⟨(2 * (t.1 : ℤ) + 5 * t.2.2, t.1 + t.2.1), by
    rw [mem_NS]
    push_cast
    omega⟩
  map_zero' := by
    apply Subtype.ext
    simp
  map_add' s t := by
    apply Subtype.ext
    apply Prod.ext
    · simp only [Prod.fst_add, Prod.snd_add, AddSubmonoid.coe_add]
      push_cast
      ring
    · simp only [Prod.fst_add, Prod.snd_add, AddSubmonoid.coe_add]
      ring

theorem phiN_surj : Function.Surjective phiN := by
  rintro ⟨⟨a, n⟩, h⟩
  rw [mem_NS] at h
  simp only at h
  refine ⟨(((3 * a) % 5).toNat, n - ((3 * a) % 5).toNat,
    (a - 2 * ((3 * a) % 5)) / 5), ?_⟩
  apply Subtype.ext
  apply Prod.ext
  · show 2 * ((((3 * a) % 5).toNat : ℕ) : ℤ) + 5 * ((a - 2 * ((3 * a) % 5)) / 5) = a
    omega
  · show ((3 * a) % 5).toNat + (n - ((3 * a) % 5).toNat) = n
    omega

theorem fg_of_surj {A : Type*} [AddMonoid A] (f : ℕ × ℕ × ℤ →+ A)
    (hf : Function.Surjective f) :
    ∃ s : Finset A, AddSubmonoid.closure (↑s : Set A) = ⊤ :=
  (AddMonoid.fg_of_surjective f hf).fg_top

/-- The isomorphism `M × ℤ ≃+ N × ℤ`. -/
def prodIso : (MS × ℤ) ≃+ (NS × ℤ) where
  toFun x := (⟨(2 * x.1.1.1 + 5 * x.2, x.1.1.2), by
    have h := (mem_MS _).1 x.1.2
    rw [mem_NS]
    simp only
    omega⟩, x.1.1.1 + 3 * x.2)
  invFun y := (⟨(3 * y.1.1.1 - 5 * y.2, y.1.1.2), by
    have h := (mem_NS _).1 y.1.2
    rw [mem_MS]
    simp only
    omega⟩, - y.1.1.1 + 2 * y.2)
  left_inv x := by
    apply Prod.ext
    · apply Subtype.ext
      apply Prod.ext
      · simp only
        ring
      · rfl
    · simp only
      ring
  right_inv y := by
    apply Prod.ext
    · apply Subtype.ext
      apply Prod.ext
      · simp only
        ring
      · rfl
    · simp only
      ring
  map_add' x y := by
    apply Prod.ext
    · apply Subtype.ext
      apply Prod.ext
      · simp only [Prod.fst_add, Prod.snd_add, AddSubmonoid.coe_add]
        ring
      · simp only [Prod.fst_add, Prod.snd_add, AddSubmonoid.coe_add]
    · simp only [Prod.fst_add, Prod.snd_add, AddSubmonoid.coe_add]
      ring

/-- The unit `(5, 0)` of `M`. -/
def uM : MS := ⟨(5, 0), by rw [mem_MS]; norm_num⟩

/-- The unit `(-5, 0)` of `M`. -/
def uM' : MS := ⟨(-5, 0), by rw [mem_MS]; norm_num⟩

/-- The element `(0, 1)` of `M`. -/
def xM : MS := ⟨(0, 1), by rw [mem_MS]; norm_num⟩

/-- The element `(1, 1)` of `M`. -/
def yM : MS := ⟨(1, 1), by rw [mem_MS]; norm_num⟩

theorem key (z : MS) :
    5 • z + (-z.1.1).toNat • uM = (5 * z.1.2) • xM + (z.1.1).toNat • uM := by
  apply Subtype.ext
  apply Prod.ext
  · simp only [AddSubmonoid.coe_add, AddSubmonoidClass.coe_nsmul, Prod.fst_add, Prod.smul_fst,
      uM, xM]
    simp only [nsmul_eq_mul]
    push_cast
    omega
  · simp only [AddSubmonoid.coe_add, AddSubmonoidClass.coe_nsmul, Prod.snd_add, Prod.smul_snd,
      uM, xM]
    simp only [smul_eq_mul]
    omega

theorem arith (a b c : ℤ) (ha : 3 * a % 5 ≤ 1) (hb : 3 * b % 5 ≤ 1) (hab : b = a + c)
    (hc : c = 1 ∨ c = -1) : False := by
  have h1 : a % 5 = 0 ∨ a % 5 = 1 ∨ a % 5 = 2 ∨ a % 5 = 3 ∨ a % 5 = 4 := by omega
  subst hab
  rcases hc with rfl | rfl <;> rcases h1 with h | h | h | h | h <;> omega

theorem not_iso (f : MS ≃+ NS) : False := by
  -- the two coordinate homomorphisms of `f`
  let g1 : MS →+ ℤ := (AddMonoidHom.fst ℤ ℕ).comp (NS.subtype.comp f.toAddMonoidHom)
  let g2 : MS →+ ℕ := (AddMonoidHom.snd ℤ ℕ).comp (NS.subtype.comp f.toAddMonoidHom)
  have hN : ∀ z : MS, (3 * g1 z) % 5 ≤ (g2 z : ℤ) := fun z => (mem_NS _).1 (f z).2
  have g1symm : ∀ w : NS, g1 (f.symm w) = w.1.1 := fun w => by
    show ((f (f.symm w)) : ℤ × ℕ).1 = w.1.1
    rw [f.apply_symm_apply]
  have g2symm : ∀ w : NS, g2 (f.symm w) = w.1.2 := fun w => by
    show ((f (f.symm w)) : ℤ × ℕ).2 = w.1.2
    rw [f.apply_symm_apply]
  -- `f` maps the unit `(5, 0)` to level zero
  have hu0 : g2 uM = 0 := by
    have h : uM + uM' = 0 := by
      apply Subtype.ext
      apply Prod.ext <;> simp [uM, uM']
    have h2 := congrArg g2 h
    rw [map_add, map_zero] at h2
    omega
  have hkey1 : ∀ z : MS, 5 * g1 z + ((-z.1.1).toNat : ℤ) * g1 uM
      = ((5 * z.1.2 : ℕ) : ℤ) * g1 xM + ((z.1.1).toNat : ℤ) * g1 uM := fun z => by
    have h := congrArg g1 (key z)
    simpa only [map_add, map_nsmul, nsmul_eq_mul, Nat.cast_ofNat] using h
  have hkey2 : ∀ z : MS, 5 * g2 z = (5 * z.1.2) * g2 xM := fun z => by
    have h := congrArg g2 (key z)
    simp only [map_add, map_nsmul, smul_eq_mul, hu0, mul_zero, add_zero] at h
    exact h
  -- the level of `f (0, 1)` is one
  have hx1 : g2 xM = 1 := by
    have h := hkey2 (f.symm ⟨(0, 1), by rw [mem_NS]; norm_num⟩)
    rw [g2symm] at h
    simp only at h
    have h3 : (f.symm ⟨(0, 1), by rw [mem_NS]; norm_num⟩).1.2 * g2 xM = 1 := by
      nlinarith
    exact Nat.eq_one_of_mul_eq_one_left h3
  -- `f (5, 0) = (5 * c, 0)` with `c = 1` or `c = -1`
  have hw2 := hkey2 (f.symm ⟨(5, 0), by rw [mem_NS]; norm_num⟩)
  rw [g2symm, hx1] at hw2
  simp only at hw2
  have hw1 := hkey1 (f.symm ⟨(5, 0), by rw [mem_NS]; norm_num⟩)
  rw [g1symm] at hw1
  simp only at hw1
  have hwm := (mem_MS _).1 (f.symm ⟨(5, 0), by rw [mem_NS]; norm_num⟩).2
  generalize (f.symm ⟨(5, 0), by rw [mem_NS]; norm_num⟩).1 = pq at hw1 hw2 hwm
  obtain ⟨p, q⟩ := pq
  simp only at hw1 hw2 hwm
  have hq : q = 0 := by omega
  subst hq
  have hNu := hN uM
  rw [hu0] at hNu
  obtain ⟨c, hc⟩ : ∃ c : ℤ, g1 uM = 5 * c := ⟨g1 uM / 5, by omega⟩
  obtain ⟨d, hd⟩ : ∃ d : ℤ, p = 5 * d := ⟨p / 5, by omega⟩
  have hdc : d * c = 1 := by
    have e1 : ((p.toNat : ℤ) - ((-p).toNat : ℤ)) = p := by omega
    have e2 : (25 : ℤ) = ((p.toNat : ℤ) - ((-p).toNat : ℤ)) * g1 uM := by
      push_cast at hw1
      linear_combination hw1
    rw [e1, hc, hd] at e2
    nlinarith
  have hc1 : c = 1 ∨ c = -1 := by
    have h := Int.eq_one_or_neg_one_of_mul_eq_one' hdc
    omega
  -- `5 • (1, 1) = 5 • (0, 1) + (5, 0)` in `M`
  have hrel : 5 • yM = 5 • xM + uM := by
    apply Subtype.ext
    apply Prod.ext <;> simp [uM, xM, yM]
  have hr1 := congrArg g1 hrel
  have hr2 := congrArg g2 hrel
  simp only [map_add, map_nsmul, nsmul_eq_mul, smul_eq_mul, hu0, hx1, Nat.cast_ofNat] at hr1 hr2
  have hNx := hN xM
  have hNy := hN yM
  rw [hx1] at hNx
  have hy1 : g2 yM = 1 := by omega
  rw [hy1] at hNy
  push_cast at hNx hNy
  have hxy : g1 yM = g1 xM + c := by omega
  exact arith _ _ _ hNx hNy hxy hc1

end MO432310

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_432310.main) := by
  intro h
  obtain ⟨f⟩ := h (ULift MO432310.MS) (ULift MO432310.NS) (ULift ℤ)
    (MO432310.fg_of_surj
      (AddEquiv.ulift.symm.toAddMonoidHom.comp MO432310.phiM)
      (AddEquiv.ulift.symm.surjective.comp MO432310.phiM_surj))
    (MO432310.fg_of_surj
      (AddEquiv.ulift.symm.toAddMonoidHom.comp MO432310.phiN)
      (AddEquiv.ulift.symm.surjective.comp MO432310.phiN_surj))
    (MO432310.fg_of_surj
      (AddEquiv.ulift.symm.toAddMonoidHom.comp (AddMonoidHom.snd ℕ ℤ |>.comp (AddMonoidHom.snd ℕ (ℕ × ℤ))))
      (AddEquiv.ulift.symm.surjective.comp (fun z => ⟨(0, 0, z), rfl⟩)))
    ⟨(AddEquiv.prodCongr AddEquiv.ulift AddEquiv.ulift).trans
      (MO432310.prodIso.trans (AddEquiv.prodCongr AddEquiv.ulift.symm AddEquiv.ulift.symm))⟩
  exact MO432310.not_iso (AddEquiv.ulift.symm.trans (f.trans AddEquiv.ulift))
