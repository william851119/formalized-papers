import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Data.Real.Archimedean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace AlmostNets
open Finset

private theorem multichoose_weight (t r : ℕ) (x : ℝ) (h0 : 0≤x) (h1 : x≤1) :
    (Nat.multichoose t r : ℝ)*x^r*(1-x)^t ≤ 1 := by
  have hx : 0≤1-x := sub_nonneg.mpr h1
  have h := Finset.single_le_sum (s:=Finset.range (t+r+1))
    (f:=fun i : ℕ ↦ x^i*(1-x)^(t+r-i)*((t+r).choose i : ℝ))
    (fun i _ ↦ by positivity : ∀ i∈Finset.range (t+r+1), 0≤x^i*(1-x)^(t+r-i)*((t+r).choose i : ℝ))
    (Finset.mem_range.mpr (by omega : r<t+r+1))
  rw [← add_pow,add_sub_cancel,one_pow] at h
  dsimp only at h
  rw [Nat.add_sub_cancel] at h
  have c : Nat.multichoose t r ≤ (t+r).choose r := by
    rw [Nat.multichoose_eq]
    exact Nat.choose_le_choose r (by omega)
  calc
    _ ≤ ((t+r).choose r : ℝ)*x^r*(1-x)^t := by
      gcongr
    _ ≤ 1 := by linarith

private theorem multichoose_lower {N t : ℕ} {Y : ℝ} (hy : 4≤Y)
    (h : ∀ r M : ℕ, 1≤r → 1≤M → M≤N → (M:ℝ) ≤ (1+M/Y^r)*(Nat.multichoose t r : ℝ))
    {r : ℕ} (hr : 1≤r) (bound : Y^r ≤ N) :
    Y^r ≤ 4*(Nat.multichoose t r : ℝ) := by
  have hy1 : 1≤Y^r := one_le_pow₀ (by linarith)
  let M : ℕ := ⌊Y^r⌋₊
  have mlo : 1≤M := (Nat.one_le_floor_iff _).mpr hy1
  have mle : (M:ℝ)≤Y^r := Nat.floor_le (by linarith)
  have less : Y^r < (M:ℝ)+1 := Nat.lt_floor_add_one _
  have hh := h r M hr mlo (by exact_mod_cast mle.trans bound)
  have rat : (M:ℝ)/Y^r ≤ 1 := (div_le_one (by linarith)).mpr mle
  have hh' : (M:ℝ) ≤ 2*(Nat.multichoose t r : ℝ) := hh.trans
    (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))
  have mz : 1≤(M:ℝ) := by exact_mod_cast mlo
  linarith

private theorem multichoose_forces_dimension {t r : ℕ} {Y : ℝ} (hy : 4≤Y) (hr : 4≤r)
    (lower : Y^r ≤ 4*(Nat.multichoose t r : ℝ)) :
    (r:ℝ)*Real.log 2*Y ≤ 8*t := by
  have ypos : 0<Y := by linarith
  let x := 2/Y
  have xp : 0<x := div_pos (by norm_num) ypos
  have xs : x≤1/2 := (div_le_iff₀ ypos).mpr (by linarith)
  have op : 0<1-x := by linarith
  have bin := multichoose_weight t r x xp.le (by linarith)
  have calc1 := mul_le_mul_of_nonneg_right lower (show 0≤x^r*(1-x)^t by positivity)
  have id : Y^r*x^r=(2:ℝ)^r := by rw [← mul_pow]; dsimp [x]; field_simp
  have powbound : (2:ℝ)^r*(1-x)^t ≤ 4 := by
    rw [← id]
    nlinarith only [calc1,bin]
  have lg := Real.log_le_log (by positivity) powbound
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow] at lg
  have log4 : Real.log 4 = 2*Real.log 2 := by
    rw [show (4:ℝ)=2^2 by norm_num,Real.log_pow]; norm_num
  rw [log4] at lg
  have el := Real.log_le_sub_one_of_pos (inv_pos.mpr op)
  rw [Real.log_inv] at el
  have upper : (1-x)⁻¹-1≤2*x := by
    rw [inv_eq_one_div]
    apply (sub_le_iff_le_add).mpr
    apply (div_le_iff₀ op).mpr
    nlinarith [mul_nonneg xp.le (sub_nonneg.mpr xs)]
  have tail := mul_le_mul_of_nonneg_left (el.trans upper) (Nat.cast_nonneg t : (0:ℝ)≤t)
  have hh : 4≤(r:ℝ) := by exact_mod_cast hr
  have hl : 0<Real.log 2 := Real.log_pos (by norm_num)
  have v : (r:ℝ)*Real.log 2 ≤ 4*t*x := by nlinarith [mul_nonneg (sub_nonneg.mpr hh) hl.le]
  dsimp [x] at v
  have eq : (4*(t:ℝ)*(2/Y))*Y=8*t := by field_simp; ring
  exact (mul_le_mul_of_nonneg_right v ypos.le).trans_eq eq

/-- Scalar form of the tensor-power estimate used for the perturbed identity. -/
theorem alon_numeric (N t : ℕ) (Y : ℝ) (hy : 4≤Y) (hN : Y≤N)
    (ranks : ∀ r M : ℕ, 1≤r → 1≤M → M≤N → (M:ℝ) ≤ (1+M/Y^r)*(Nat.multichoose t r : ℝ)) :
    (Real.log 2/32)*(Y*Real.log N/Real.log Y) ≤ t := by
  have ypos : 0<Y := by linarith
  have ylog : 0<Real.log Y := Real.log_pos (by linarith)
  have npos : 0<(N:ℝ) := ypos.trans_le hN
  let R := Real.log N/Real.log Y
  have one : 1≤R := (one_le_div ylog).mpr (Real.log_le_log ypos hN)
  let r : ℕ := ⌊R⌋₊
  have rpos : 1≤r := (Nat.one_le_floor_iff _).mpr one
  have upper : (r:ℝ)≤R := Nat.floor_le (by linarith)
  have floor : R < (r:ℝ)+1 := Nat.lt_floor_add_one _
  have ypow : Y^r ≤ N := by
    apply (Real.log_le_log_iff (by positivity) npos).mp
    rw [Real.log_pow]
    exact (le_div_iff₀ ylog).mp upper
  have single := multichoose_lower hy ranks (r:=1) (by decide) (by simpa using hN)
  simp [Nat.multichoose_one_right] at single
  have half : R ≤ 2*(r:ℝ) := by
    have : 1≤(r:ℝ) := by exact_mod_cast rpos
    linarith
  have lpos : 0<Real.log 2 := Real.log_pos (by norm_num)
  have lone : Real.log 2≤1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have result : (r:ℝ)*Real.log 2*Y ≤ 16*t := by
    by_cases hr : 4≤r
    · have w := multichoose_forces_dimension hy hr (multichoose_lower hy ranks rpos ypow)
      linarith [Nat.cast_nonneg (α:=ℝ) t]
    · have tr : (r:ℝ)≤4 := by exact_mod_cast (show r≤4 by omega)
      have a := mul_le_mul tr lone lpos.le (by norm_num : (0:ℝ)≤4)
      nlinarith [mul_le_mul_of_nonneg_right a ypos.le]
  have xh := mul_le_mul_of_nonneg_right half (mul_nonneg lpos.le ypos.le)
  change _ ≤ (t:ℝ)
  rw [mul_div_assoc]
  change Real.log 2/32*(Y*R) ≤ _
  nlinarith

end AlmostNets
