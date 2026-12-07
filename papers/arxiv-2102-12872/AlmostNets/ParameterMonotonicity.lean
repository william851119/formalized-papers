import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace AlmostNets
open Real

theorem rank_rhs_step {d q k : ℕ} (hq : 2≤q) (hk : 1≤k) (room : 2*(k+1)≤d) :
    log (d.choose (k+1))/(q:ℝ)^(2*(k+1)) < log (d.choose k)/(q:ℝ)^(2*k) := by
  have monot (i : ℕ) (hi : 1 ≤ i) (endpt : i ≤ d/2) : d ≤ d.choose i := by
    induction i,hi using Nat.le_induction with
    | base => simp
    | succ i _ ih => exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))
  have enough := monot k hk (by omega)
  have mul := Nat.choose_succ_right_eq d k
  have step : d.choose (k+1) ≤ (d.choose k)^2 := calc
    _ ≤ d.choose (k+1)*(k+1) := Nat.le_mul_of_pos_right _ (by omega)
    _ = _ := mul
    _ ≤ d.choose k*d.choose k := Nat.mul_le_mul_left _ ((Nat.sub_le _ _).trans enough)
    _ = _ := (sq _).symm
  have pos : 1<(d.choose k : ℝ) := by exact_mod_cast (show 1<d.choose k by omega)
  have pos' : 0<(d.choose (k+1):ℝ) := by exact_mod_cast (Nat.choose_pos (by omega : k+1≤d))
  have cmp := Real.log_le_log pos' (show (d.choose (k+1):ℝ)≤(d.choose k:ℝ)^2 by exact_mod_cast step)
  rw [Real.log_pow] at cmp
  have qp : 0<(q:ℝ) := by exact_mod_cast (show 0<q by omega)
  have sqg : 2<(q:ℝ)^2 := by nlinarith [show (2:ℝ)≤q by exact_mod_cast hq]
  have strict := mul_lt_mul_of_pos_left sqg (Real.log_pos pos)
  have res : log (d.choose (k+1)) < log (d.choose k)*(q:ℝ)^2 := by
    norm_num only [Nat.cast_ofNat] at cmp
    linarith
  rw [show 2*(k+1)=2*k+2 by omega,pow_add,div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [mul_lt_mul_of_pos_right res (show 0<(q:ℝ)^(2*k) by positivity)]

theorem rank_rhs_strictAnti (d q : ℕ) (hq : 2≤q) :
    StrictAntiOn (fun k : ℕ ↦ log (d.choose k)/(q:ℝ)^(2*k)) (Set.Icc 1 (d/2)) := by
  intro k hk l hl hkl
  change 1≤k ∧ k≤d/2 at hk
  change 1≤l ∧ l≤d/2 at hl
  induction l,hkl using Nat.le_induction with
  | base => exact rank_rhs_step hq hk.1 (by omega)
  | succ l h ih => exact (rank_rhs_step hq (by omega) (by omega)).trans (ih ⟨by omega,by omega⟩)

end AlmostNets
