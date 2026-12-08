import EntropyTuran.Tents.ProductBound
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace EntropyTuran.Tents
open Finset Real
open scoped BigOperators

/-- The right hand side of (A.1), the condition in Theorem 8.3. -/
noncomputable def thresholdSum (r s : ℕ) : ℝ :=
  ∑ j∈range (s-1), ((j+1:ℕ):ℝ)/((r:ℝ)-(j+1:ℕ))

private theorem triangle_sum (n : ℕ) :
    2*(∑ j∈range n, ((j+1:ℕ):ℝ)) = n*((n:ℝ)+1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ,Nat.cast_succ]; linarith

theorem threshold_lower {r s : ℕ} (hs : 0<s) (sr : s≤r) :
    (s:ℝ)*(s-1) ≤ 2*r*thresholdSum r s := by
  have tri := triangle_sum (s-1)
  rw [Nat.cast_sub hs,Nat.cast_one] at tri
  have cmp := sum_le_sum (s:=range (s-1)) (fun j hj => show ((j+1:ℕ):ℝ) ≤ r*(((j+1:ℕ):ℝ)/(r-(j+1:ℕ))) by
    have lt := mem_range.mp hj
    have rp : (0:ℝ)<r-(j+1:ℕ) := sub_pos.mpr (by exact_mod_cast (show j+1<r by omega))
    rw [mul_div_assoc',le_div_iff₀ rp]
    nlinarith [sq_nonneg ((j+1:ℕ):ℝ)])
  rw [←mul_sum] at cmp
  unfold thresholdSum
  nlinarith only [cmp,tri]

theorem threshold_upper {r s : ℕ} (hs : 0<s) (sr : s≤r) :
    2*((r:ℝ)-s+1)*thresholdSum r s ≤ (s:ℝ)*(s-1) := by
  have tri := triangle_sum (s-1)
  rw [Nat.cast_sub hs,Nat.cast_one] at tri
  have cmp := sum_le_sum (s:=range (s-1)) (fun j hj => show
      ((r:ℝ)-s+1)*(((j+1:ℕ):ℝ)/(r-(j+1:ℕ))) ≤ ((j+1:ℕ):ℝ) by
    have lt := mem_range.mp hj
    have le : ((j+1:ℕ):ℝ) ≤ (s:ℝ)-1 := by
      rw [←Nat.cast_one (R:=ℝ),←Nat.cast_sub hs]
      exact_mod_cast lt
    have rp : (0:ℝ)<r-(j+1:ℕ) := sub_pos.mpr (by exact_mod_cast (show j+1<r by omega))
    rw [mul_div_assoc',div_le_iff₀ rp]
    nlinarith [mul_nonneg (Nat.cast_nonneg (j+1) : (0:ℝ)≤_) (sub_nonneg.mpr le)])
  rw [←mul_sum] at cmp
  unfold thresholdSum
  nlinarith only [cmp,tri]

private theorem log_cell {x : ℝ} (h : 1<x) :
    1/x ≤ log (x/(x-1)) ∧ log (x/(x-1)) ≤ 1/(x-1) := by
  have p : 0<x := by linarith
  have q : 0<x-1 := by linarith
  have lo := one_sub_inv_le_log_of_pos (div_pos p q)
  have hi := log_le_sub_one_of_pos (div_pos p q)
  constructor
  · apply le_trans _ lo
    rw [inv_div]
    field_simp
    linarith
  · apply hi.trans
    field_simp
    linarith

private theorem log_sum (r : ℕ) (n : ℕ) (lt : n+1<r) :
    let L := (r:ℝ)*log (((r:ℝ)-1)/(r-(n+1:ℕ)))-n-thresholdSum r (n+1)
    0 ≤ L ∧ L ≤ r*(1/(r-(n+1:ℕ))-1/((r:ℝ)-1)) := by
  dsimp only
  induction n with
  | zero =>
    have rp : (r:ℝ)-1≠0 := by
      have h : (1:ℝ)<r := by exact_mod_cast lt
      linarith
    simp [thresholdSum,rp]
  | succ n ih =>
    obtain ⟨lo,hi⟩ := ih (by omega)
    let x := (r:ℝ)-(n+1:ℕ)
    have xp : 1<x := by
      have h : ((n+1:ℕ):ℝ)+1 < r := by exact_mod_cast lt
      dsimp only [x]; linarith
    have rp : (0:ℝ)<r := Nat.cast_pos.mpr (by omega)
    have q : 0<x-1 := by linarith
    have a : (0:ℝ)<r-1 := by dsimp only [x] at xp; linarith [Nat.cast_nonneg (n+1) (α:=ℝ)]
    have xp0 : 0<x := by linarith
    obtain ⟨l,u⟩ := log_cell xp
    have logEq : log (((r:ℝ)-1)/(r-(n+1+1:ℕ))) = log (((r:ℝ)-1)/x)+log (x/(x-1)) := by
      have sub : (r:ℝ)-(n+1+1:ℕ) = x-1 := by dsimp [x]; push_cast; ring
      rw [sub,←log_mul (div_ne_zero a.ne' xp0.ne') (div_ne_zero xp0.ne' q.ne')]
      congr 1
      field_simp
    have next : thresholdSum r (n+1+1) = thresholdSum r (n+1)+(n+1:ℕ)/x := by
      simp only [thresholdSum,Nat.add_sub_cancel,sum_range_succ,x]
    have step : 1+((n+1:ℕ):ℝ)/x = (r:ℝ)/x := by
      field_simp
      dsimp [x]; ring
    rw [logEq,next]
    have sub : (r:ℝ)-(n+1+1:ℕ) = x-1 := by dsimp [x]; push_cast; ring
    rw [sub]
    change 0 ≤ (r:ℝ)*log (((r:ℝ)-1)/x)-n-thresholdSum r (n+1) at lo
    change (r:ℝ)*log (((r:ℝ)-1)/x)-n-thresholdSum r (n+1) ≤ r*(1/x-1/(r-1)) at hi
    rw [Nat.cast_succ]
    simp only [div_eq_mul_inv,one_mul,Nat.cast_succ] at step l u lo hi ⊢
    constructor <;> nlinarith only [lo,hi,step,mul_le_mul_of_nonneg_left l rp.le,
      mul_le_mul_of_nonneg_left u rp.le]

/-- Lemma A.1, with explicit constants for the asymptotic estimates.
The logarithmic bounds follow by comparing each summand with the integral
over its unit interval, using the two endpoint values. -/
theorem lemmaA_1 {k r s : ℕ} (hk : 2≤k) (hs : 0<s) (sk : s≤k) (kr : k≤r)
    (good : thresholdSum r s ≤ (k:ℝ)-s) :
    (s:ℝ)^2 ≤ 4*r*(k-s) ∧ (r:ℝ) ≤ 16*(r-s) ∧
    let err := (r:ℝ)*log (((r:ℝ)-1)/(r-s))-(s-1)-thresholdSum r s
    0 ≤ err ∧ err ≤ 32*s/r := by
  have sr := sk.trans kr
  have r2 : (2:ℝ)≤r := by exact_mod_cast hk.trans kr
  have rp : (0:ℝ)<r := by linarith
  have sp : (1:ℝ)≤s := by exact_mod_cast hs
  have growth := (threshold_lower hs sr).trans (mul_le_mul_of_nonneg_left good (by positivity))
  have first : (s:ℝ)^2 ≤ 4*r*(k-s) := by
    by_cases one : s=1
    · subst s; have k2 : (2:ℝ)≤k := by exact_mod_cast hk
      push_cast
      nlinarith [mul_nonneg rp.le (sub_nonneg.mpr k2)]
    · have s2 : (2:ℝ)≤s := by exact_mod_cast (show 2≤s by omega)
      nlinarith [mul_nonneg (Nat.cast_nonneg s : (0:ℝ)≤_) (sub_nonneg.mpr s2)]
  have gap : (r:ℝ) ≤ 16*(r-s) := by
    have hkr : (k:ℝ)≤r := by exact_mod_cast kr
    by_contra! small
    have shalf : (r:ℝ)/2 < s := by linarith
    nlinarith [mul_nonneg rp.le (sub_nonneg.mpr hkr),
      mul_nonneg (sub_nonneg.mpr shalf.le) (add_nonneg (Nat.cast_nonneg s) (half_pos rp).le),
      mul_pos rp (sub_pos.mpr small)]
  have sg : s<r := by exact_mod_cast (show (s:ℝ)<r by linarith)
  have eq : s-1+1=s := by omega
  have est := log_sum r (s-1) (by omega)
  rw [eq,Nat.cast_sub hs,Nat.cast_one] at est
  refine ⟨first,gap,est.1,est.2.trans ?_⟩
  have pos : (0:ℝ)<r-s := sub_pos.mpr (by exact_mod_cast sg)
  have p1 : (0:ℝ)<r-1 := by linarith
  field_simp
  nlinarith only [mul_nonneg (Nat.cast_nonneg s : (0:ℝ)≤_) (sub_nonneg.mpr gap),
    mul_nonneg (mul_nonneg (Nat.cast_nonneg s : (0:ℝ)≤_) pos.le) (sub_nonneg.mpr r2),
    mul_nonneg (sub_nonneg.mpr gap) (mul_nonneg (Nat.cast_nonneg s) rp.le),sq_nonneg (r:ℝ)]

end EntropyTuran.Tents
