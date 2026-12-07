import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace SmallVC
noncomputable section

/-- The factor in the estimate for missing edges, after dividing by n. -/
def upperScale (d : ℕ) (n s : ℝ) : ℝ :=
  s ^ (-1 / ((d:ℝ)-1)) * n ^ ((d:ℝ)-1) +
    n ^ (((d:ℝ)^2 - 2*d)/(d-1)) + s^2 * n ^ ((d:ℝ)-2)

def scaleExponent (d : ℕ) : ℝ := ((d:ℝ)-1)/(2*d-1)

/-- The exponent of the error term in Theorem 1.4. -/
def upperExponent (d : ℕ) : ℝ := (d:ℝ)-1-1/(4*d-2)

private theorem exponent_bounds {d : ℕ} (hd : 2 ≤ d) :
    0 ≤ scaleExponent d ∧ scaleExponent d ≤ 1/2 := by
  have h : (2:ℝ) ≤ d := by exact_mod_cast hd
  unfold scaleExponent
  constructor
  · exact div_nonneg (by linarith) (by linarith)
  · apply (div_le_iff₀ (by linarith : (0:ℝ)<2*d-1)).mpr
    linarith

/-- Rounding the balancing parameter upward costs at most a factor of two,
and makes it an admissible integer for the transversal lemma. -/
theorem upper_parameter {d : ℕ} (hd : 2 ≤ d) (c : ℝ) (hc : 1 ≤ c) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∃ s : ℕ, 1 ≤ s ∧
      4*c*s ≤ n ∧ (n:ℝ) ^ scaleExponent d ≤ s ∧
      (s:ℝ) ≤ 2*(n:ℝ) ^ scaleExponent d := by
  refine ⟨max 1 ⌈(8*c)^2⌉₊,?_⟩
  intro n hn
  have n1 : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have big : (8*c)^2 ≤ (n:ℝ) := (Nat.le_ceil _).trans
    (by exact_mod_cast (show ⌈(8*c)^2⌉₊ ≤ n by omega))
  let u := (n:ℝ)^scaleExponent d
  have u1 : 1 ≤ u := Real.one_le_rpow n1 (exponent_bounds hd).1
  have top : u ≤ Real.sqrt n := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le n1 (exponent_bounds hd).2
  have sq := Real.sq_sqrt (show 0 ≤ (n:ℝ) by positivity)
  have root : 8*c ≤ Real.sqrt n := by nlinarith [Real.sqrt_nonneg (n:ℝ)]
  have ceil := (Nat.ceil_lt_add_one (show 0 ≤ u by linarith)).le
  have bound : (⌈u⌉₊:ℝ) ≤ 2*u := by linarith
  refine ⟨⌈u⌉₊,?_,?_,Nat.le_ceil u,bound⟩
  · exact_mod_cast u1.trans (Nat.le_ceil u)
  · calc 4*c*(⌈u⌉₊:ℝ) ≤ (8*c)*Real.sqrt n := by nlinarith [mul_nonneg (by linarith : 0≤c) (sub_nonneg.mpr (bound.trans (by linarith : 2*u≤2*Real.sqrt n)))]
         _ ≤ Real.sqrt n * Real.sqrt n := mul_le_mul_of_nonneg_right root (Real.sqrt_nonneg _)
         _ = _ := by nlinarith

theorem upper_scale_bound {d : ℕ} (hd : 2 ≤ d) {n s : ℝ} (n1 : 1 ≤ n)
    (low : n ^ scaleExponent d ≤ s) (high : s ≤ 2*n ^ scaleExponent d) :
    upperScale d n s ≤ 6*n^((d:ℝ)-1-1/(2*d-1)) := by
  have dr : (2:ℝ) ≤ d := by exact_mod_cast hd
  have dp : 0 < (d:ℝ)-1 := by linarith
  have den : (0:ℝ) < 2*d-1 := by linarith
  have np : 0 < n := by linarith
  have sp : 0 < s := lt_of_lt_of_le (Real.rpow_pos_of_pos np _) low
  let e := (d:ℝ)-1-1/(2*d-1)
  have first : s ^ (-1/((d:ℝ)-1))*n^((d:ℝ)-1) ≤ n^e := by
    calc _ ≤ (n^scaleExponent d)^(-1/((d:ℝ)-1))*n^((d:ℝ)-1) :=
            mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos np _) low (div_nonpos_of_nonpos_of_nonneg (by norm_num) dp.le)) (Real.rpow_nonneg np.le _)
         _ = _ := by
           rw [←Real.rpow_mul np.le,←Real.rpow_add np]
           congr 1
           dsimp [scaleExponent,e]
           field_simp
           ring
  have mid : n ^ (((d:ℝ)^2-2*d)/(d-1)) ≤ n^e := by
    apply Real.rpow_le_rpow_of_exponent_le n1
    dsimp [e]
    rw [show ((d:ℝ)^2-2*d)/(d-1) = (d:ℝ)-1-1/(d-1) by field_simp; ring]
    exact sub_le_sub_left (one_div_le_one_div_of_le dp (by linarith)) _
  have last : s^2*n^((d:ℝ)-2) ≤ 4*n^e := by
    calc _ ≤ (2*n^scaleExponent d)^2*n^((d:ℝ)-2) :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ sp.le high _) (Real.rpow_nonneg np.le _)
         _ = _ := by
           rw [mul_pow,←Real.rpow_two (n^scaleExponent d),←Real.rpow_mul np.le]
           rw [mul_assoc,←Real.rpow_add np]
           rw [show scaleExponent d*2 + ((d:ℝ)-2) = e by dsimp [scaleExponent,e]; simp only [div_eq_mul_inv]; nlinarith only [mul_inv_cancel₀ den.ne']]
           norm_num
  change _ ≤ 6*n^e
  unfold upperScale
  linarith

private theorem binomial_linear (a k d : ℕ) :
    a.choose (d+1) + k*a.choose d ≤ (a+k).choose (d+1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show a+(k+1)=(a+k)+1 by omega,Nat.choose_succ_succ,Nat.succ_mul]
    change _ ≤ (a+k).choose d + (a+k).choose (d+1)
    have := Nat.choose_le_choose d (show a≤a+k by omega)
    omega

/-- The two leading binomial terms of Claims 3.8 and 3.9 count disjoint
parts of the family of d-sets avoiding a fixed element of J. -/
theorem upper_binomial {n j d : ℕ} (hj : 1 ≤ j) (jn : j ≤ n) (hd : 1 ≤ d) :
    (n-j).choose d + (j-1)*(n-j).choose (d-1) ≤ (n-1).choose d := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show d ≠ 0 by omega)
  simpa only [Nat.succ_sub_one,show n-j+(j-1)=n-1 by omega] using binomial_linear (n-j) (j-1) k

/-- The square root of the edge deficit in Claim 3.8 determines the
exponent of the final error term. -/
theorem upper_error {d : ℕ} (hd : 2 ≤ d) {n s j c C₄ K : ℝ}
    (n1 : 1 ≤ n) (c₄ : 0 ≤ C₄)
    (j0 : 0 ≤ j) (jcap : j ≤ c*s) (kcap : K ≤ C₄*upperScale d n s)
    (low : n^scaleExponent d ≤ s) (high : s ≤ 2*n^scaleExponent d) :
    K + Real.sqrt (K*n^((d:ℝ)-1)) + n^((d:ℝ)-2) + j^2*n^((d:ℝ)-2) ≤
      (6*C₄ + Real.sqrt (6*C₄) + 1 + 6*c^2) * n^upperExponent d := by
  let e := (d:ℝ)-1-1/(2*d-1)
  let D := upperExponent d
  have dr : (2:ℝ) ≤ d := by exact_mod_cast hd
  have den : (0:ℝ) < 2*d-1 := by linarith
  have np : 0<n := by linarith
  have sp : 0<s := (Real.rpow_pos_of_pos np _).trans_le low
  have half : 1/(4*(d:ℝ)-2) = (1/(2*d-1))/2 := by
    rw [div_div,show 4*(d:ℝ)-2=(2*d-1)*2 by ring]
  have loss : 1/(2*(d:ℝ)-1) ≤ 1 := (div_le_one den).mpr (by linarith)
  have loss0 : 0 ≤ 1/(2*(d:ℝ)-1) := by positivity
  have eD : e ≤ D := by dsimp [e,D,upperExponent]; rw [half]; linarith
  have dD : (d:ℝ)-2 ≤ D := by dsimp [D,upperExponent]; rw [half]; linarith
  have scale : upperScale d n s ≤ 6*n^e := upper_scale_bound hd n1 low high
  have k : K ≤ (6*C₄)*n^e := by
    calc K ≤ C₄*(6*n^e) := kcap.trans (mul_le_mul_of_nonneg_left scale c₄)
         _ = _ := by ring
  have k' : K ≤ (6*C₄)*n^D := k.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le n1 eD) (by positivity))
  have root : Real.sqrt (K*n^((d:ℝ)-1)) ≤ Real.sqrt (6*C₄)*n^D := by
    calc _ ≤ Real.sqrt ((6*C₄)*n^e * n^((d:ℝ)-1)) :=
           Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right k (Real.rpow_nonneg np.le _))
         _ = _ := by
           rw [mul_assoc,←Real.rpow_add np,Real.sqrt_mul (by positivity : 0 ≤ 6*C₄),
             Real.sqrt_eq_rpow (n^(e+((d:ℝ)-1))),←Real.rpow_mul np.le]
           have h : (e + ((d:ℝ)-1))*(1/2) = D := by
             dsimp [e,D,upperExponent]
             rw [half]
             ring
           rw [h]
  have small : n^((d:ℝ)-2) ≤ n^D := Real.rpow_le_rpow_of_exponent_le n1 dD
  have sq : s^2*n^((d:ℝ)-2) ≤ upperScale d n s := by
    unfold upperScale
    exact le_add_of_nonneg_left (by positivity)
  have j' : j^2*n^((d:ℝ)-2) ≤ (6*c^2)*n^D := by
    calc _ ≤ (c*s)^2*n^((d:ℝ)-2) := mul_le_mul_of_nonneg_right
             (pow_le_pow_left₀ j0 jcap _) (Real.rpow_nonneg np.le _)
         _ = c^2*(s^2*n^((d:ℝ)-2)) := by ring
         _ ≤ c^2*(6*n^e) := mul_le_mul_of_nonneg_left (sq.trans scale) (sq_nonneg c)
         _ = (6*c^2)*n^e := by ring
         _ ≤ (6*c^2)*n^D := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le n1 eD) (by positivity)
  change _ ≤ _*n^D
  linarith

end
end SmallVC
