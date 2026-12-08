import Mathlib.Analysis.SpecialFunctions.Choose
import Mathlib.Topology.Algebra.Order.LiminfLimsup

namespace EdgeInducibility
open Real Filter Asymptotics
open scoped Topology
noncomputable section

theorem limsup_times_limit (u v : ℕ→ℝ) (L : ℝ) (h : Tendsto v atTop (𝓝 L))
    (up : ∀n,0≤u n) (ub : IsBoundedUnder (·≤·) atTop u) (vp : ∀n,0≤v n) :
    limsup (fun n=>u n*v n) atTop = limsup u atTop*L := by
  have low := le_limsup_mul (Frequently.of_forall up) ub (Eventually.of_forall vp) h.isBoundedUnder_le
  have high := limsup_mul_le (Frequently.of_forall up) ub (Eventually.of_forall vp) h.isBoundedUnder_le
  rw [h.liminf_eq] at low
  rw [h.limsup_eq] at high
  exact le_antisymm high low

theorem choose_ratio_limit (k : ℕ) : Tendsto (fun n : ℕ=>(n.choose k:ℝ)/(n:ℝ)^k) atTop
    (𝓝 (1/(k.factorial:ℝ))) := by
  have fact : (k.factorial:ℝ)≠0 := by exact_mod_cast k.factorial_ne_zero
  have nz : ∀ᶠ n : ℕ in atTop, (n:ℝ)^k/(k.factorial:ℝ)≠0 := by
    filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    positivity
  have ratio := (isEquivalent_iff_tendsto_one nz).mp (isEquivalent_choose k)
  apply (ratio.div_const (k.factorial:ℝ)).congr'
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  change (n.choose k:ℝ)/((n:ℝ)^k/k.factorial)/k.factorial=_
  field_simp

/-- The binomial and power normalizations used on opposite sides of the pinching estimate. -/
theorem limsup_choose_normalization (k : ℕ) (f : ℕ→ℕ) (bound : ∀n,f n≤n.choose k) :
    limsup (fun n:ℕ=>(f n:ℝ)/(n:ℝ)^k) atTop =
      limsup (fun n:ℕ=>(f n:ℝ)/(n.choose k:ℝ)) atTop / k.factorial := by
  let u (n : ℕ) : ℝ := (f n:ℝ)/(n.choose k:ℝ)
  let v (n : ℕ) : ℝ := (n.choose k:ℝ)/(n:ℝ)^k
  have h := limsup_times_limit u v _ (choose_ratio_limit k) (fun n=>by unfold u; positivity)
    (isBoundedUnder_of_eventually_le (a:=1) (Eventually.of_forall fun n=>by
      exact div_le_one_of_le₀ (by exact_mod_cast bound n) (Nat.cast_nonneg _)))
    (fun n=>by unfold v; positivity)
  rw [←mul_one_div]
  refine Eq.trans (limsup_congr ?_) h
  filter_upwards [eventually_ge_atTop k] with n hn
  have pos : (n.choose k:ℝ)≠0 := by exact_mod_cast (Nat.choose_pos hn).ne'
  unfold u v
  field_simp

end
end EdgeInducibility
