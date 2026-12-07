import AlmostNets.TheoremTwo
import Mathlib.Analysis.SpecialFunctions.Log.Base

namespace AlmostNets
open Filter Real Asymptotics
open scoped Topology

/-- With a fixed integer base the classical quality parameter log_q(m) of
large exact nets grows at least linearly in their dimension. -/
theorem exact_net_parameter_linear (q : ℕ) (hq : 2≤q)
    (n : ℕ → ℕ) (m : ℕ → ℝ) (P : (d : ℕ) → Finset (Point d))
    (nets : ∀ᶠ d in atTop, IsAlmostNet q (n d) (m d) 0 (P d) ∧ d≤n d ∧ 0<m d) :
    ∃ c : ℝ, 0<c ∧ ∀ᶠ d : ℕ in atTop, c*d ≤ logb q (m d) := by
  have q1 : 1<(q:ℝ) := by exact_mod_cast (show 1<q by omega)
  have qp := zero_lt_one.trans q1
  have qlog := log_pos q1
  let cap : ℝ := min (1/8) (1/(q:ℝ)^2)
  have pos : 0<cap := lt_min (by norm_num) (by positivity)
  let c := cap/2
  have h := theorem_two_exponential q hq c (half_pos pos) (half_lt_self pos) n m (fun _ => 0) P
    (nets.mono fun _ h => ⟨h.1,h.2.1,h.2.2,le_rfl⟩) (by simp)
  let rate := 2*c*(1-2*log q/log (1/c))
  let C := lowerConstant*(q:ℝ)^(-2:ℝ)
  have rp : 0<rate := h.1
  have cpos : 0<C := mul_pos lowerConstant_pos (rpow_pos_of_pos qp _)
  refine ⟨rate/(2*log q),div_pos rp (by positivity),?_⟩
  have growing := (tendsto_const_mul_atTop_of_pos (half_pos rp)).2
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [h.2,growing.eventually_ge_atTop (-log C)] with d bound enough
  have lg := log_le_log (mul_pos cpos (exp_pos (rate*d))) bound
  rw [log_mul cpos.ne' (exp_pos _).ne',log_exp] at lg
  rw [logb,le_div_iff₀ qlog]
  have id : rate/(2*log q)*(d:ℝ)*log q = rate/2*d := by field_simp
  rw [id]
  change -log C≤rate/2*d at enough
  linarith

end AlmostNets
