import Nikodym.ShellNumerics

/-! Explicit constants and exponents for the two fixed-order constructions. -/

open scoped BigOperators
namespace Nikodym

variable {ι R : Type*} [Fintype ι] [AddCommGroup R] {h k : ℕ}

noncomputable def digitScale (k h : ℕ) (P : ℝ) := 4*((k:ℝ)+1)*h^2*P
noncomputable def mixedConstant (k h : ℕ) (P : ℝ) : ℝ :=
  (2 * ((2*digitScale k h P)^k)^h * (2*(h:ℝ)^2*P+1)^k)⁻¹
noncomputable def planeConstant (h : ℕ) (P : ℝ) : ℝ :=
  (((h:ℝ)^3*P^2+1)*(2*(h:ℝ)^2*P+1))⁻¹
noncomputable def mixedExponent (k h : ℕ) : ℝ := h*((k:ℝ)+1 - (1/(2:ℝ))^k) - (k+2)
noncomputable def planeExponent (h : ℕ) : ℝ := (h:ℝ)*3/2-2

theorem mixedConstant_pos (k h : ℕ) (P : ℝ) (hP : 0 < P) (hh : 0 < h) : 0 < mixedConstant k h P := by
  unfold mixedConstant digitScale
  positivity

theorem planeConstant_pos (h : ℕ) (P : ℝ) (hP : 0 ≤ P) : 0 < planeConstant h P := by
  unfold planeConstant
  positivity

private theorem y_shell (B : Module.Basis ι ℤ R) (hc : Fintype.card ι = h)
    (P T : ℝ) (T1 : 1 ≤ T) (y : ℕ)
    (hy : ((coeffBox B T).ncard:ℝ) ≤ (2*(h:ℝ)^2*P*T+1)*y) :
    T^(h:ℝ) ≤ (2*(h:ℝ)^2*P+1)*T*y := by
  rw [Real.rpow_natCast]
  have b := coeffBox_volume_lower B T (by linarith)
  rw [hc] at b
  apply (b.trans hy).trans (mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _))
  linarith

theorem mixed_shell_count (B : Module.Basis ι ℤ R) (hc : Fintype.card ι = h)
    (hh : 0 < h) (k : ℕ) (P T : ℝ) (hP : 0 < P) (T1 : 1 ≤ T) (x y : ℕ)
    (hx : (∏ i : Fin k, ((coeffBox B ((dyadicRadix T i:ℝ)/digitScale k h P)).ncard : ℝ)) ≤ (T^2+1)*x)
    (hy : ((coeffBox B T).ncard:ℝ) ≤ (2*(h:ℝ)^2*P*T+1)*y) :
    mixedConstant k h P * T^mixedExponent k h ≤ (x:ℝ)*y^k := by
  let e := 1-(1/(2:ℝ))^k
  let C := digitScale k h P
  have Cp : 0 < C := by unfold C digitScale; positivity
  have T0 : 0 < T := by linarith
  have xb := digit_volume_lower B k T C T1 Cp
  rw [hc, div_pow, ← Real.rpow_mul_natCast T0.le] at xb
  have bound : T^2+1 ≤ 2*T^2 := by nlinarith [one_le_pow₀ T1 (n:=2)]
  have hxb := (div_le_iff₀ (by positivity)).mp (xb.trans (hx.trans
    (mul_le_mul_of_nonneg_right bound (Nat.cast_nonneg x))))
  have xpow : T^(e*h) ≤ (2*((2*C)^k)^h)*T^(2:ℝ)*x := by
    rw [Real.rpow_two]; dsimp only [e]; linarith only [hxb]
  have ypow := y_shell B hc P T T1 y hy
  have est := shell_count_power T T0 k x y (2*((2*C)^k)^h) (2*(h:ℝ)^2*P+1) (e*h) h 2 1
    (by positivity) (by positivity) xpow (by simpa only [Real.rpow_one] using ypow)
  exact (show (e*h-2)+((h:ℝ)-1)*k = mixedExponent k h by unfold e mixedExponent; ring) ▸ est

theorem plane_shell_count (B : Module.Basis ι ℤ R) (hc : Fintype.card ι = h)
    (P T : ℝ) (hP : 0 ≤ P) (T1 : 1 ≤ T) (x y : ℕ)
    (hx : ((coeffBox B (Real.sqrt T)).ncard : ℝ) ≤ ((h:ℝ)^3*P^2*T+1)*x)
    (hy : ((coeffBox B T).ncard:ℝ) ≤ (2*(h:ℝ)^2*P*T+1)*y) :
    planeConstant h P * T^planeExponent h ≤ (x:ℝ)*y := by
  have T0 : 0 < T := by linarith
  have xb := coeffBox_volume_lower B (Real.sqrt T) (Real.sqrt_nonneg _)
  rw [hc] at xb
  conv_lhs at xb => rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast T0.le]
  have xpow : T^((1/(2:ℝ))*h) ≤ ((h:ℝ)^3*P^2+1)*T^(1:ℝ)*x := by
    rw [Real.rpow_one]
    apply (xb.trans hx).trans (mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _))
    linarith
  have est := shell_count_power T T0 1 x y ((h:ℝ)^3*P^2+1) (2*(h:ℝ)^2*P+1)
    ((1/(2:ℝ))*h) h 1 1 (by positivity) (by positivity) xpow
    (by simpa only [Real.rpow_one] using y_shell B hc P T T1 y hy)
  simp only [Nat.cast_one, mul_one, pow_one] at est
  rw [show ((1/(2:ℝ))*h-1)+((h:ℝ)-1) = planeExponent h by unfold planeExponent; ring] at est
  exact est

/-- The exponent of q after substituting the mixed-digit scale. -/
theorem mixedExponent_div (k h : ℕ) (hh : 0 < h) :
    mixedExponent k h/h = (k:ℝ)+1-(1/(2:ℝ))^k-((k:ℝ)+2)/h := by
  have hn : (h:ℝ) ≠ 0 := by exact_mod_cast hh.ne'
  unfold mixedExponent
  field_simp

theorem planeExponent_div (h : ℕ) (hh : 0 < h) :
    planeExponent h/h = 3/(2:ℝ)-2/h := by
  have hn : (h:ℝ) ≠ 0 := by exact_mod_cast hh.ne'
  unfold planeExponent
  field_simp

end Nikodym
