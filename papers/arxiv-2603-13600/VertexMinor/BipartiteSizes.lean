import VertexMinor.FairEstimates
import Mathlib.Analysis.Complex.ExponentialBounds

namespace VertexMinor.Bipartite
set_option maxHeartbeats 1000000
open Filter Real
noncomputable section

def blockSize (b : ℕ) (q : ℝ) := ⌊q^2*b/1024⌋₊
def pivotSize (b : ℕ) := b/4

/-- Parameters for side switches, fair diagonal pivots and the biased pivot block. -/
structure Sizes (a b k m t : ℕ) (q : ℝ) : Prop where
  two : 2≤m
  pos : 0<t
  fit : k+2*m+2*t≤b
  mix : (k:ℝ)+4*m≤q^2*t/6
  total : ((a+b:ℕ):ℝ)^k*(2:ℝ)^(k^2+k)*
    ((2:ℝ)^(2*k^2)*(7/8:ℝ)^m+2*(m:ℝ)^k/(2:ℝ)^m+
      (2:ℝ)^(-(q^2*t/6))+2*(1-q)^t) ≤ 6*exp (-(q^2*b)/65536)

theorem sizes {a b k : ℕ} {q : ℝ} (balance : b≤a) (hq : 0≤q) (half : q≤1/2)
    (large : 4096≤q^2*b) (root : (k:ℝ)≤q*sqrt b/262144)
    (budget : k*log a≤q^2*b/262144) : Sizes a b k (blockSize b q) (pivotSize b) q := by
  let z := q^2*b
  let m := blockSize b q
  let t := pivotSize b
  have positive : 0≤z := by dsimp [z]; positivity
  have cap : z≤b := by
    dsimp [z]
    apply mul_le_of_le_one_left (by positivity)
    nlinarith [mul_nonneg hq (show 0≤1/2-q by linarith)]
  have b1 : 4096≤b := by exact_mod_cast (show (4096:ℝ)≤b by linarith)
  have a1 : 2≤a := by omega
  have apos : 0<(a:ℝ) := by exact_mod_cast (show 0<a by omega)
  have ll : 1/2≤log 2 := by linarith [log_two_gt_d9]
  have lu : log 2≤1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have a2 : log 2≤log a := log_le_log (by norm_num) (by exact_mod_cast a1)
  have k0 : (0:ℝ)≤k := by positivity
  have linear : (k:ℝ)≤z/131072 := by nlinarith [mul_nonneg k0 (show 0≤log a-1/2 by linarith)]
  have square : (k:ℝ)^2≤z/262144 := by
    have h := sq_le_sq' (show -(q*sqrt b/262144)≤(k:ℝ) by have := mul_nonneg hq (sqrt_nonneg (b:ℝ)); linarith) root
    have ez : (q*sqrt b)^2=z := by dsimp [z]; rw [mul_pow,Real.sq_sqrt (by positivity)]
    nlinarith
  have mupper : (m:ℝ)≤z/1024 := Nat.floor_le (by positivity)
  have mlower : z/1024<(m:ℝ)+1 := Nat.lt_floor_add_one _
  have two : 2≤m := by exact_mod_cast (show (2:ℝ)≤m by linarith)
  have mp : 0<(m:ℝ) := by exact_mod_cast (show 0<m by omega)
  have tupper : 4*t≤b := by dsimp [t,pivotSize]; omega
  have tlower : b≤5*t := by dsimp [t,pivotSize]; omega
  have t5 : (b:ℝ)≤5*t := by exact_mod_cast tlower
  have t4 : 4*(t:ℝ)≤b := by exact_mod_cast tupper
  have zt : z≤5*(q^2*t) := by dsimp [z]; nlinarith [mul_le_mul_of_nonneg_left t5 (sq_nonneg q)]
  have fit : k+2*m+2*t≤b := by exact_mod_cast (show (k:ℝ)+2*m+2*t≤b by linarith)
  refine ⟨two,by omega,fit,by linarith,?_⟩
  have lm : log m≤log a := log_le_log mp (by exact_mod_cast (show m≤a by omega))
  have countNat (x : ℝ) (xp : 0<x) (j : ℕ) : x^j=exp (j*log x) := by rw [exp_nat_mul,exp_log xp]
  have sumPos : 0<((a+b:ℕ):ℝ) := by positivity
  have sumLog : log ((a+b:ℕ):ℝ)≤log 2+log a := by
    rw [←log_mul (by norm_num) apos.ne']
    apply log_le_log sumPos
    push_cast
    exact_mod_cast (show a+b≤2*a by omega)
  let D : ℝ := ((a+b:ℕ):ℝ)^k*(2:ℝ)^(k^2+k)
  have dc : D≤exp (z/32768) := by
    dsimp only [D]
    rw [countNat _ sumPos, countNat 2 (by norm_num),←exp_add,exp_le_exp]
    push_cast
    have enum := mul_le_mul_of_nonneg_left sumLog k0
    push_cast at enum
    have h1 := mul_le_mul_of_nonneg_left a2 k0
    have h2 := mul_le_mul_of_nonneg_left lu (show 0≤(k:ℝ)^2+k by positivity)
    nlinarith
  have fair : (2:ℝ)^(2*k^2)*(7/8:ℝ)^m≤exp (-z/16384) := by
    have er : 7/8≤exp (-(1/8:ℝ)) := by linarith [add_one_le_exp (-(1/8:ℝ))]
    apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) er m) (by positivity)).trans
    rw [countNat 2 (by norm_num),←exp_nat_mul,←exp_add,exp_le_exp]
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left lu (show 0≤2*(k:ℝ)^2 by positivity)]
  have align : (m:ℝ)^k/(2:ℝ)^m≤exp (-z/16384) := by
    rw [countNat _ mp,countNat 2 (by norm_num),←exp_sub,exp_le_exp]
    nlinarith [mul_le_mul_of_nonneg_left lm k0,mul_le_mul_of_nonneg_left ll mp.le]
  have mixing : (2:ℝ)^(-(q^2*t/6))≤exp (-z/16384) := by
    rw [rpow_def_of_pos (by norm_num : (0:ℝ)<2),exp_le_exp]
    nlinarith [mul_le_mul_of_nonneg_right ll (show 0≤q^2*t by positivity)]
  have rank : (1-q)^t≤exp (-z/16384) := by
    apply (pow_le_pow_left₀ (show 0≤1-q by linarith) (one_sub_le_exp_neg q) t).trans
    rw [←exp_nat_mul,exp_le_exp]
    have qt : q^2≤q := by nlinarith [mul_nonneg hq (show 0≤1-q by linarith)]
    nlinarith [mul_le_mul_of_nonneg_right qt (show (0:ℝ)≤t by positivity)]
  let E := (2:ℝ)^(2*k^2)*(7/8:ℝ)^m+2*(m:ℝ)^k/(2:ℝ)^m+
    (2:ℝ)^(-(q^2*t/6))+2*(1-q)^t
  change D*E ≤ 6*exp (-z/65536)
  have Ecap : E≤6*exp (-z/16384) := by
    dsimp only [E]
    rw [mul_div_assoc]
    linarith only [fair,align,mixing,rank]
  have Enonneg : 0≤E := by
    have : 0≤1-q := by linarith
    dsimp only [E]; positivity
  apply (mul_le_mul dc Ecap Enonneg (exp_pos _).le).trans
  rw [←mul_assoc,mul_comm _ (6:ℝ),mul_assoc,←exp_add]
  apply mul_le_mul_of_nonneg_left (exp_le_exp.mpr _) (by norm_num)
  linarith

end
end VertexMinor.Bipartite
