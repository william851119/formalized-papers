import Oddtown.Basic
import Mathlib.Analysis.Real.Pi.Bounds

namespace Oddtown
open Real
noncomputable section

/-- The two contributions from Fourier inversion with the ceiling
choice of the number of selected columns in Lemma 3.5. -/
theorem decay_constants {d : ℝ} (hd : 0≤d) {p : ℕ} (hp : 3≤p) {k : ℕ}
    (hk : k=⌈d/(12*(p:ℝ)^2*log₂ p)⌉₊) :
    (2:ℝ)^k*(1/(p:ℝ)^k+exp (-(π^2)*(d/36)/(2*(p:ℝ)^2))) ≤
      3*(2:ℝ)^(-d/(36*(p:ℝ)^2)) := by
  have hp3 : (3:ℝ)≤p := by exact_mod_cast hp
  have pp : (0:ℝ)<p := by linarith
  let B := d/(12*(p:ℝ)^2)
  let u := B/log₂ p
  have logbound : (3/2:ℝ)≤log₂ p := by
    have h := Real.logb_le_logb_of_le (b:=2) (by norm_num) (x:=(2:ℝ)^3) (y:=(p:ℝ)^2)
      (by norm_num) (by nlinarith [sq_nonneg ((p:ℝ)-3)])
    rw [Real.logb_pow,Real.logb_pow,Real.logb_self_eq_one (by norm_num)] at h
    change 3/2≤Real.logb 2 p
    norm_num at h
    linarith
  have lp : 0<log₂ p := by linarith
  have bp : 0≤B := by dsimp [B]; positivity
  have up : 0≤u := div_nonneg bp lp.le
  have ul : u*log₂ p=B := div_mul_cancel₀ B lp.ne'
  have hk' : k=⌈u⌉₊ := by simpa only [u,B,div_div] using hk
  have kl : u≤k := hk' ▸ Nat.le_ceil u
  have ku : (k:ℝ)≤u+1 := hk' ▸ (Nat.ceil_lt_add_one up).le
  have twoU : u≤2*B/3 := by nlinarith only [ul,mul_le_mul_of_nonneg_left logbound up]
  have firstExp : (k:ℝ)-log₂ p*k ≤ -B/3 := by
    have h := mul_le_mul_of_nonneg_right kl (show 0≤log₂ p-1 by linarith)
    nlinarith only [ul,twoU,h]
  have expPower : (p:ℝ)^k=(2:ℝ)^(log₂ p*(k:ℝ)) := by
    unfold log₂
    rw [Real.rpow_mul (by norm_num),Real.rpow_logb (by norm_num) (by norm_num) pp,Real.rpow_natCast]
  have first : (2:ℝ)^k*(1/(p:ℝ)^k)≤(2:ℝ)^(-B/3) := by
    rw [expPower,mul_one_div,←Real.rpow_natCast (2:ℝ) k,←Real.rpow_sub (by norm_num)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) firstExp
  have ex : exp (-(π^2)*(d/36)/(2*(p:ℝ)^2)) ≤ (2:ℝ)^(-B) := by
    rw [Real.rpow_def_of_pos (by norm_num),Real.exp_le_exp]
    have hpi := Real.pi_gt_three
    have hl := Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)
    have hc : 6*Real.log 2≤π^2 := by nlinarith only [hpi,hl,sq_nonneg (π-3)]
    dsimp [B]
    field_simp
    nlinarith only [mul_le_mul_of_nonneg_right hc hd]
  have second : (2:ℝ)^k*exp (-(π^2)*(d/36)/(2*(p:ℝ)^2))≤2*(2:ℝ)^(-B/3) := by
    refine (mul_le_mul_of_nonneg_left ex (by positivity)).trans ?_
    rw [←Real.rpow_natCast (2:ℝ) k,←Real.rpow_add (by norm_num),
      show 2*(2:ℝ)^(-B/3)=(2:ℝ)^(1+(-B/3)) by rw [Real.rpow_add (by norm_num),Real.rpow_one]]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have scale : -B/3= -d/(36*(p:ℝ)^2) := by dsimp [B]; ring
  rw [mul_add,←scale]
  linarith

/-- The logarithmic rearrangement in the reduction from Lemma 3.5 to
Lemma 3.3. Here k is bounded by the number of successful binary inputs. -/
theorem rank_from_binary_support_bound {p d k : ℕ} (hp : 0<p)
    (bound : (k:ℝ) ≤ (2:ℝ)^d*(3*(2:ℝ)^(-(d:ℝ)/(36*(p:ℝ)^2)))) :
    (1+1/(36*(p:ℝ)^2))*(log₂ k-2) ≤ d := by
  let c : ℝ := 1/(36*(p:ℝ)^2)
  have nn : 0≤c := by dsimp [c]; positivity
  by_cases empty : k=0
  · subst k
    rw [Nat.cast_zero]
    change (1+c)*(log₂ (0:ℝ)-2)≤d
    rw [show log₂ 0=0 by simp [log₂]]
    exact (mul_nonpos_of_nonneg_of_nonpos (by linarith) (by norm_num)).trans (Nat.cast_nonneg d)
  have positive : (0:ℝ)<k := by exact_mod_cast Nat.pos_of_ne_zero empty
  have weaken : (k:ℝ) ≤ (2:ℝ)^((2:ℝ)+d-(d:ℝ)*c) := by
    calc
      _ ≤ (2:ℝ)^d*(3*(2:ℝ)^(-(d:ℝ)/(36*(p:ℝ)^2))) := bound
      _ ≤ (2:ℝ)^d*(4*(2:ℝ)^(-(d:ℝ)/(36*(p:ℝ)^2))) := by gcongr; norm_num
      _ = _ := by
        have eq : (2:ℝ)+d-(d:ℝ)*c=(d:ℝ)+(2+(-(d:ℝ)/(36*(p:ℝ)^2))) := by dsimp [c]; ring
        rw [eq,Real.rpow_add (by norm_num),Real.rpow_add (by norm_num),Real.rpow_natCast]
        norm_num
  have logBound : log₂ k-2 ≤ (d:ℝ)-(d:ℝ)*c := by
    have take := (Real.logb_le_iff_le_rpow (by norm_num : (1:ℝ)<2) positive).mpr weaken
    change Real.logb 2 k-2≤_
    linarith
  change (1+c)*(log₂ k-2)≤d
  calc
    _ ≤ (1+c)*((d:ℝ)-(d:ℝ)*c) := mul_le_mul_of_nonneg_left logBound (by linarith)
    _ = d-(d:ℝ)*c^2 := by ring
    _ ≤ _ := sub_le_self _ (by positivity)

end
end Oddtown
