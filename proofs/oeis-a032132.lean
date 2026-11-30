import OMAStatements.S_oeis_a032132
import Mathlib

namespace A032132Sol

open PowerSeries

/-- reduction `x ↦ 0` on coefficients -/
noncomputable def phi : PowerSeries (Polynomial ℚ) →+* PowerSeries ℚ :=
  PowerSeries.map Polynomial.constantCoeff

/-- constant embedding on coefficients -/
noncomputable def iota : PowerSeries ℚ →+* PowerSeries (Polynomial ℚ) :=
  PowerSeries.map Polynomial.C

/-- coefficientwise division by `x` -/
noncomputable def divx (F : PowerSeries (Polynomial ℚ)) : PowerSeries (Polynomial ℚ) :=
  PowerSeries.mk fun n => (coeff n F).divX

theorem decomp (F : PowerSeries (Polynomial ℚ)) :
    F = iota (phi F) + C Polynomial.X * divx F := by
  refine PowerSeries.ext fun n => ?_
  simp only [iota, phi, divx, map_add, coeff_map, coeff_C_mul, coeff_mk,
    Polynomial.constantCoeff_apply]
  have h := Polynomial.divX_mul_X_add (coeff n F)
  rw [mul_comm, add_comm] at h
  exact h.symm

theorem phi_X : phi (X : PowerSeries (Polynomial ℚ)) = X := by
  simp [phi]

theorem phi_x : phi (C (Polynomial.X : Polynomial ℚ)) = 0 := by
  simp [phi]

theorem iota_X : iota (X : PowerSeries ℚ) = X := by
  simp [iota]

theorem phi_iota (g : PowerSeries ℚ) : phi (iota g) = g := by
  refine PowerSeries.ext fun n => ?_
  simp [phi, iota]

theorem doubled_decomp (G : PowerSeries (Polynomial ℚ)) :
    OMA.S_oeis_a032132.doubled (X + C Polynomial.X * G) =
      X ^ 2 + C Polynomial.X ^ 2 * OMA.S_oeis_a032132.doubled G := by
  refine PowerSeries.ext fun k => ?_
  rw [← map_pow, map_add, coeff_C_mul, coeff_X_pow]
  simp only [OMA.S_oeis_a032132.doubled, coeff_mk, map_add, coeff_C_mul, coeff_X]
  by_cases hk : Even k
  · have hiff : (k / 2 = 1) ↔ k = 2 := by
      obtain ⟨m, rfl⟩ := hk
      omega
    by_cases h2 : k = 2
    · subst h2
      simp
    · have h3 : ¬ (k / 2 = 1) := fun h => h2 (hiff.mp h)
      simp [hk, h2, h3]
  · have h2 : k ≠ 2 := by
      rintro rfl
      exact hk (by decide)
    simp [hk, h2]


theorem alg2 {A : Type*} [CommRing A] [IsDomain A] (x y G E : A) (hx : x ≠ 0)
    (h : 2 * (y + x * G - y) * (1 - (y + x * G)) * (1 - (y ^ 2 + x ^ 2 * E)) =
      x * ((y + x * G) ^ 2 * (1 - (y ^ 2 + x ^ 2 * E)) +
        (1 + (y + x * G)) * (y ^ 2 + x ^ 2 * E) * (1 - (y + x * G)))) :
    2 * G * (1 - (y + x * G)) * (1 - (y ^ 2 + x ^ 2 * E)) =
      (y + x * G) ^ 2 * (1 - (y ^ 2 + x ^ 2 * E)) +
        (1 + (y + x * G)) * (y ^ 2 + x ^ 2 * E) * (1 - (y + x * G)) := by
  have h' : x * (2 * G * (1 - (y + x * G)) * (1 - (y ^ 2 + x ^ 2 * E)) -
      ((y + x * G) ^ 2 * (1 - (y ^ 2 + x ^ 2 * E)) +
        (1 + (y + x * G)) * (y ^ 2 + x ^ 2 * E) * (1 - (y + x * G)))) = 0 := by
    linear_combination h
  exact sub_eq_zero.mp ((mul_eq_zero.mp h').resolve_left hx)

theorem alg3 {A : Type*} [CommRing A] [IsDomain A] (x y g H E : A) (hx : x ≠ 0)
    (hg : g * (1 - y) = y ^ 2)
    (h : 2 * (g + x * H) * (1 - (y + x * (g + x * H))) * (1 - (y ^ 2 + x ^ 2 * E)) =
      (y + x * (g + x * H)) ^ 2 * (1 - (y ^ 2 + x ^ 2 * E)) +
        (1 + (y + x * (g + x * H))) * (y ^ 2 + x ^ 2 * E) * (1 - (y + x * (g + x * H)))) :
    ∃ P1 : A, (2 * H - 2 * g ^ 2 - 2 * y * H - 2 * y * g - 2 * y ^ 2 * H + 2 * y ^ 2 * g ^ 2
      + 2 * y ^ 3 * H + 4 * y ^ 3 * g) + x * P1 = 0 := by
  refine ⟨- E - 2*g*E - 4*g*H - g^2 - 2*y*H + 2*y*g*E + 2*y^2*E + 4*y^2*g*H + 2*y^2*g^2
    + 4*y^3*H - 2*x*H*E - 2*x*H^2 - 2*x*g*H + 2*x*g^2*E + 2*x*y*H*E + 4*x*y*g*E
    + 2*x*y^2*H^2 + 4*x*y^2*g*H - x^2*H^2 + 4*x^2*g*H*E + 2*x^2*g^2*E + 4*x^2*y*H*E
    + 2*x^2*y^2*H^2 + 2*x^3*H^2*E + 4*x^3*g*H*E + 2*x^4*H^2*E, ?_⟩
  have h' : x * ((2 * H - 2 * g ^ 2 - 2 * y * H - 2 * y * g - 2 * y ^ 2 * H + 2 * y ^ 2 * g ^ 2
      + 2 * y ^ 3 * H + 4 * y ^ 3 * g) + x * (- E - 2*g*E - 4*g*H - g^2 - 2*y*H + 2*y*g*E
    + 2*y^2*E + 4*y^2*g*H + 2*y^2*g^2
    + 4*y^3*H - 2*x*H*E - 2*x*H^2 - 2*x*g*H + 2*x*g^2*E + 2*x*y*H*E + 4*x*y*g*E
    + 2*x*y^2*H^2 + 4*x*y^2*g*H - x^2*H^2 + 4*x^2*g*H*E + 2*x^2*g^2*E + 4*x^2*y*H*E
    + 2*x^2*y^2*H^2 + 2*x^3*H^2*E + 4*x^3*g*H*E + 2*x^4*H^2*E)) = 0 := by
    linear_combination h - 2 * (1 - y ^ 2) * hg
  exact (mul_eq_zero.mp h').resolve_left hx

theorem alg4 {A : Type*} [CommRing A] [IsDomain A] (y g h : A) (h2 : (2 : A) ≠ 0)
    (hy : 1 - y ≠ 0) (hg : g * (1 - y) = y ^ 2)
    (hP : 2 * h - 2 * g ^ 2 - 2 * y * h - 2 * y * g - 2 * y ^ 2 * h + 2 * y ^ 2 * g ^ 2
      + 2 * y ^ 3 * h + 4 * y ^ 3 * g = 0) :
    h * ((1 - y) ^ 3 * (1 + y)) = y ^ 3 + y ^ 4 - y ^ 5 := by
  have h' : 2 * ((1 - y) * (h * ((1 - y) ^ 3 * (1 + y)) - (y ^ 3 + y ^ 4 - y ^ 5))) = 0 := by
    linear_combination (1 - y) ^ 2 * hP +
      2 * ((1 - y ^ 2) * (g * (1 - y) + y ^ 2) - (1 - y) * (2 * y ^ 3 - y)) * hg
  have h'' := (mul_eq_zero.mp ((mul_eq_zero.mp h').resolve_left h2)).resolve_left hy
  exact sub_eq_zero.mp h''

/-- the closed form -/
def f (n : ℕ) : ℚ := if n < 2 then 0 else ((n ^ 2 / 4 - 1 : ℕ) : ℚ)

theorem f_even (k : ℕ) : f (2 * k + 2) = ((k : ℚ) + 1) ^ 2 - 1 := by
  have h1 : (2 * k + 2) ^ 2 / 4 = (k + 1) ^ 2 := by
    rw [show (2 * k + 2) ^ 2 = 4 * (k + 1) ^ 2 by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have h2 : 1 ≤ (k + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
  rw [f, if_neg (by omega), h1, Nat.cast_sub h2]
  push_cast
  ring

theorem f_odd (k : ℕ) : f (2 * k + 3) = ((k : ℚ) + 1) ^ 2 + (k + 1) - 1 := by
  have h1 : (2 * k + 3) ^ 2 / 4 = (k + 1) ^ 2 + (k + 1) := by
    rw [show (2 * k + 3) ^ 2 = 4 * ((k + 1) ^ 2 + (k + 1)) + 1 by ring]
    omega
  have h2 : 1 ≤ (k + 1) ^ 2 + (k + 1) := by omega
  rw [f, if_neg (by omega), h1, Nat.cast_sub h2]
  push_cast
  ring

theorem f_rec (m : ℕ) : f (m + 6) - (f (m + 5) + f (m + 5)) + (f (m + 3) + f (m + 3))
    - f (m + 2) = 0 := by
  rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
  · rw [show 2 * k + 6 = 2 * (k + 2) + 2 by ring, show 2 * k + 5 = 2 * (k + 1) + 3 by ring,
      f_even, f_odd, f_odd, f_even]
    push_cast
    ring
  · rw [show 2 * k + 1 + 6 = 2 * (k + 2) + 3 by ring, show 2 * k + 1 + 5 = 2 * (k + 2) + 2 by ring,
      show 2 * k + 1 + 3 = 2 * (k + 1) + 2 by ring, show 2 * k + 1 + 2 = 2 * k + 3 by ring,
      f_odd, f_even, f_even, f_odd]
    push_cast
    ring

theorem T_eq : (PowerSeries.mk f : PowerSeries ℚ) * ((1 - X) ^ 3 * (1 + X)) =
    X ^ 3 + X ^ 4 - X ^ 5 := by
  have e : (PowerSeries.mk f : PowerSeries ℚ) * ((1 - X) ^ 3 * (1 + X)) =
      PowerSeries.mk f - (X ^ 1 * PowerSeries.mk f + X ^ 1 * PowerSeries.mk f)
        + (X ^ 3 * PowerSeries.mk f + X ^ 3 * PowerSeries.mk f) - X ^ 4 * PowerSeries.mk f := by
    ring
  rw [e]
  refine PowerSeries.ext fun n => ?_
  simp only [map_add, map_sub, coeff_X_pow_mul', coeff_mk, coeff_X_pow]
  have f0 : f 0 = 0 := by simp [f]
  have f1 : f 1 = 0 := by simp [f]
  have f2 : f 2 = 0 := by simp [f]
  have f3 : f 3 = 1 := by simp [f]
  have f4 : f 4 = 3 := by norm_num [f]
  have f5 : f 5 = 5 := by norm_num [f]
  rcases n with _ | _ | _ | _ | _ | _ | m
  · simp [f0]
  · simp [f0, f1]
  · simp [f1, f2]
  · simp [f0, f2, f3]
  · norm_num [f0, f1, f2, f3, f4]
  · norm_num [f0, f1, f2, f3, f4, f5]
  · have := f_rec m
    simp only [show m + 1 + 1 + 1 + 1 + 1 + 1 = m + 6 by ring]
    rw [if_pos (by omega), if_pos (by omega), if_pos (by omega), if_neg (by omega),
      if_neg (by omega), if_neg (by omega)]
    rw [show m + 6 - 1 = m + 5 by omega, show m + 6 - 3 = m + 3 by omega,
      show m + 6 - 4 = m + 2 by omega]
    linarith

end A032132Sol

open PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a032132.main := by
  intro B hB n hn
  obtain ⟨hB0, hEq⟩ := hB
  have hx0 : (C Polynomial.X : PowerSeries (Polynomial ℚ)) ≠ 0 := by
    intro h
    have h' := congrArg (coeff 0) h
    simp at h'
  have h1mX : (1 - X : PowerSeries ℚ) ≠ 0 := by
    intro h
    have h' := congrArg constantCoeff h
    simp at h'
  have h1mX2 : (1 - X ^ 2 : PowerSeries ℚ) ≠ 0 := by
    intro h
    have h' := congrArg constantCoeff h
    simp at h'
  have h2 : (2 : PowerSeries ℚ) ≠ 0 := by
    intro h
    have h' := congrArg constantCoeff h
    rw [map_ofNat, map_zero] at h'
    norm_num at h'
  -- step 1 : `B = y + x G`
  have hpB : constantCoeff (A032132Sol.phi B) = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, A032132Sol.phi, coeff_map,
      coeff_zero_eq_constantCoeff_apply, hB0, map_zero]
  have hpD : constantCoeff (A032132Sol.phi (OMA.S_oeis_a032132.doubled B)) = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, A032132Sol.phi, coeff_map,
      OMA.S_oeis_a032132.doubled, coeff_mk]
    simp [hB0]
  have e1 := congrArg A032132Sol.phi hEq
  simp only [map_mul, map_sub, map_add, map_pow, map_one, map_ofNat, A032132Sol.phi_X,
    A032132Sol.phi_x, zero_mul] at e1
  have hphiB : A032132Sol.phi B = X := by
    rcases mul_eq_zero.mp e1 with h | h
    · rcases mul_eq_zero.mp h with h | h
      · rcases mul_eq_zero.mp h with h | h
        · exact absurd h h2
        · exact sub_eq_zero.mp h
      · exfalso
        have h' := congrArg constantCoeff h
        simp [hpB] at h'
    · exfalso
      have h' := congrArg constantCoeff h
      simp [hpD] at h'
  obtain ⟨G, hBG⟩ : ∃ G : PowerSeries (Polynomial ℚ), B = X + C Polynomial.X * G := by
    refine ⟨A032132Sol.divx B, ?_⟩
    have h := A032132Sol.decomp B
    rw [hphiB, A032132Sol.iota_X] at h
    exact h
  subst hBG
  rw [A032132Sol.doubled_decomp] at hEq
  -- step 2 : `G = g + x H`, `g (1 - y) = y^2`
  have eq2 := A032132Sol.alg2 _ _ _ _ hx0 hEq
  have e2 := congrArg A032132Sol.phi eq2
  simp only [map_mul, map_sub, map_add, map_pow, map_one, map_ofNat, A032132Sol.phi_X,
    A032132Sol.phi_x, zero_mul, add_zero, zero_pow, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true] at e2
  have hg : A032132Sol.phi G * (1 - X) = X ^ 2 := by
    have h' : 2 * ((1 - X ^ 2) * (A032132Sol.phi G * (1 - X) - X ^ 2)) = (0 : PowerSeries ℚ) := by
      linear_combination e2
    exact sub_eq_zero.mp
      ((mul_eq_zero.mp ((mul_eq_zero.mp h').resolve_left h2)).resolve_left h1mX2)
  obtain ⟨H, hGH⟩ : ∃ H : PowerSeries (Polynomial ℚ),
      G = A032132Sol.iota (A032132Sol.phi G) + C Polynomial.X * H :=
    ⟨A032132Sol.divx G, A032132Sol.decomp G⟩
  generalize A032132Sol.phi G = g at hg hGH
  subst hGH
  -- step 3
  have hg' : A032132Sol.iota g * (1 - X) = X ^ 2 := by
    have h := congrArg A032132Sol.iota hg
    simpa only [map_mul, map_sub, map_one, map_pow, A032132Sol.iota_X] using h
  obtain ⟨P1, hP⟩ := A032132Sol.alg3 _ _ _ _ _ hx0 hg' eq2
  have e3 := congrArg A032132Sol.phi hP
  simp only [map_mul, map_sub, map_add, map_pow, map_ofNat, A032132Sol.phi_X,
    A032132Sol.phi_x, zero_mul, add_zero, map_zero, A032132Sol.phi_iota] at e3
  have hH := A032132Sol.alg4 _ _ _ h2 h1mX hg e3
  have hQ : ((1 - X) ^ 3 * (1 + X) : PowerSeries ℚ) ≠ 0 := by
    intro h
    have h' := congrArg constantCoeff h
    simp at h'
  have hHT : A032132Sol.phi H = PowerSeries.mk A032132Sol.f :=
    mul_right_cancel₀ hQ (hH.trans A032132Sol.T_eq.symm)
  have hc := congrArg (coeff n) hHT
  rw [A032132Sol.phi, coeff_map, coeff_mk, Polynomial.constantCoeff_apply] at hc
  have hn1 : n ≠ 1 := by omega
  simp only [map_add, coeff_C_mul, coeff_X, A032132Sol.iota, coeff_map, hn1, if_false]
  rw [A032132Sol.f, if_neg (by omega)] at hc
  rw [← hc]
  simp [Polynomial.coeff_X_mul]
