import EvenDegeneracy.Random.BalancedScale
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

namespace EvenDegeneracy.Asymptotics
open Filter Real
open scoped Topology
noncomputable section

/-- Here b = 1/2 − α. -/
def blocks (b : ℝ) (n : ℕ) : ℕ := ⌊(n:ℝ)^(1-b)⌋₊
def width (b : ℝ) (n : ℕ) : ℕ := ⌊(n:ℝ)^b/1000⌋₊

/-- A common additive window for the deleted helper count and the surviving side. -/
def window (b : ℝ) (n : ℕ) : ℝ := 2*(n:ℝ)^(2*b)+(n:ℝ)^(3/4:ℝ)+2

theorem power_grows {b : ℝ} (pos : 0<b) :
    Tendsto (fun n : ℕ => (n:ℝ)^b) atTop atTop :=
  (tendsto_rpow_atTop pos).comp tendsto_natCast_atTop_atTop

theorem power_sublinear {r : ℝ} (small : r<1) :
    Tendsto (fun n : ℕ => (n:ℝ)^r/n) atTop (𝓝 0) := by
  have h := (tendsto_rpow_neg_atTop (show 0<1-r by linarith)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  apply h.congr'
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  change (n:ℝ)^(-(1-r))=_
  rw [show -(1-r)=r-1 by ring, rpow_sub_one (by positivity)]

theorem window_sublinear {b : ℝ} (small : b<1/2) :
    Tendsto (fun n : ℕ => window b n/n) atTop (𝓝 0) := by
  have h₁ := power_sublinear (show 2*b<1 by linarith)
  have h₂ := power_sublinear (by norm_num : (3/4:ℝ)<1)
  have h₃ := power_sublinear (by norm_num : (0:ℝ)<1)
  have h := ((h₁.const_mul 2).add h₂).add (h₃.const_mul 2)
  simpa [window,add_div,mul_div_assoc,div_eq_mul_inv,add_mul,mul_assoc] using h

theorem exp_dominates_polynomial {b c : ℝ} (hb : 0<b) (hc : 0<c) (k : ℕ) :
    ∀ᶠ n : ℕ in atTop, (n:ℝ)^k ≤ exp (c*(n:ℝ)^b) := by
  have kpos : 0<(k:ℝ)+1 := by positivity
  have bound := (isLittleO_log_rpow_atTop hb).bound (div_pos hc kpos)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually bound,eventually_ge_atTop (1:ℕ)] with n h hn
  have one : 1≤(n:ℝ) := by exact_mod_cast hn
  have pos : 0<(n:ℝ) := by linarith
  simp only [Real.norm_eq_abs,abs_of_nonneg (log_nonneg one),abs_of_nonneg (rpow_nonneg pos.le _)] at h
  calc
    _ = exp ((k:ℝ)*log n) := by rw [exp_nat_mul,exp_log pos]
    _ ≤ _ := by
      apply exp_le_exp.mpr
      have := mul_le_mul_of_nonneg_left h kpos.le
      have eq : ((k:ℝ)+1)*(c/((k:ℝ)+1)*(n:ℝ)^b)=c*(n:ℝ)^b := by field_simp
      linarith [log_nonneg one]

/-- Any fixed polynomial factor in the union bounds of §§4–5 is absorbed by halving the exponent. -/
theorem polynomial_exp {b c : ℝ} (hb : 0<b) (hc : 0<c) (C : ℝ) (k : ℕ) :
    ∀ᶠ n : ℕ in atTop, C*(n:ℝ)^k*exp (-(c*(n:ℝ)^b)) ≤ exp (-(c/2*(n:ℝ)^b)) := by
  filter_upwards [exp_dominates_polynomial hb (show 0<c/2 by linarith) (k+1),
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop C] with n h hC
  have h' : C*(n:ℝ)^k≤exp (c/2*(n:ℝ)^b) := by
    calc
      _ ≤ (n:ℝ)^k*n := by rw [mul_comm]; gcongr
      _ ≤ _ := by simpa [pow_succ] using h
  calc
    _ ≤ exp (c/2*(n:ℝ)^b)*exp (-(c*(n:ℝ)^b)) := by gcongr
    _ = _ := by rw [←exp_add]; congr 1; ring

theorem window_nonneg (b : ℝ) (n : ℕ) : 0≤window b n := by unfold window; positivity

/-- The initial revealed vertices can contribute arbitrarily many helpers up to their cardinality. -/
theorem terminal_window {b : ℝ} {a u w n N : ℕ} (total : n=a+u+w)
    (balanced : |(u:ℝ)-w|≤1) (revealed : (a:ℝ)≤(n:ℝ)^(2*b)) (deleted : N≤w)
    (tail : |(N:ℝ)-((a:ℝ)+u)/2|≤(n:ℝ)^(3/4:ℝ)+a/2) :
    |(N:ℝ)-n/4|≤window b n ∧ |((w-N:ℕ):ℝ)-n/4|≤window b n := by
  have eq : (n:ℝ)=a+u+w := by exact_mod_cast total
  have h₁ := abs_le.mp balanced
  have h₂ := abs_le.mp tail
  rw [Nat.cast_sub deleted]
  unfold window
  constructor <;> apply abs_le.mpr <;> constructor <;> linarith [h₁.1,h₁.2,h₂.1,h₂.2]

theorem prefix_ceiling {b : ℝ} {a u w n used N : ℕ} (total : n=a+u+w)
    (balanced : |(u:ℝ)-w|≤1) (revealed : (a:ℝ)≤(n:ℝ)^(2*b)) (part : used≤u)
    (tail : (N:ℝ)≤a+(used:ℝ)/2+(n:ℝ)^(3/4:ℝ)) :
    (N:ℝ)≤n/4+window b n := by
  have eq : (n:ℝ)=a+u+w := by exact_mod_cast total
  have p : (used:ℝ)≤u := by exact_mod_cast part
  have h := (abs_le.mp balanced).2
  unfold window
  linarith

end
end EvenDegeneracy.Asymptotics


