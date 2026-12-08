import BrownErdosSos.EvenUpper
import BrownErdosSos.Cleanup
import BrownErdosSos.Densities
import Mathlib.Analysis.SpecificLimits.Basic

namespace BrownErdosSos
open Filter
open scoped Topology
noncomputable section

theorem cleanup_error_limit {t : ℕ} (ht : 0<t) :
    Tendsto (fun n : ℕ=>(n.choose (t-1):ℝ)/(n:ℝ)^t) atTop (𝓝 0) := by
  have bound := (choose_density_limit (t-1)).mul (tendsto_one_div_atTop_nhds_zero_nat (𝕜:=ℝ))
  rw [mul_zero] at bound
  apply bound.congr'
  filter_upwards with n
  conv_rhs => rw [show t=(t-1)+1 by omega,pow_succ]
  simp [div_eq_mul_inv,mul_assoc,mul_comm]

theorem cleanup_limsup {r t k : ℕ} (ht : 2≤t) (tr : t<r) (hk : 2≤k) {a : ℝ}
    (cap : ∀n : ℕ,(g r t k n:ℝ)≤a*(n.choose t:ℝ)) :
    limsup (density r t k) atTop≤a/(t.factorial:ℝ) := by
  let c : ℝ := ((k-1:ℕ):ℝ)^2
  let up (n : ℕ) := a*((n.choose t:ℝ)/(n:ℝ)^t)+c*((n.choose (t-1):ℝ)/(n:ℝ)^t)
  have lim : Tendsto up atTop (𝓝 (a/(t.factorial:ℝ))) := by
    simpa only [mul_zero,add_zero,mul_one_div,up] using
      ((choose_density_limit t).const_mul a).add ((cleanup_error_limit (show 0<t by omega)).const_mul c)
  rw [← lim.limsup_eq]
  apply limsup_le_limsup _ (isCoboundedUnder_le_of_eventually_le atTop
    (Eventually.of_forall fun n=>show 0≤density r t k n by unfold density; positivity)) lim.isBoundedUnder_le
  filter_upwards with n
  have loss : (f r n ((r-t)*k+t) k:ℝ)≤g r t k n+c*(n.choose (t-1):ℝ) := by
    dsimp [c]; exact_mod_cast theorem2_3 ht tr hk n
  have num := loss.trans (add_le_add_left (cap n) _)
  have scaled := div_le_div_of_nonneg_right num (show 0≤(n:ℝ)^t by positivity)
  simpa only [up,density,add_div,mul_div_assoc] using scaled

/-- General upper limit from the forest of components and t-sets. -/
theorem odd_limsup {r t k : ℕ} (ht : 2≤t) (tr : t<r) (hk : 2≤k) :
    limsup (density r t k) atTop≤(2:ℝ)/((t.factorial:ℝ)*(2*(r.choose t:ℝ)-1)) := by
  have cpos := Nat.choose_pos tr.le
  have one : (1:ℝ)≤r.choose t := by exact_mod_cast cpos
  have den : (0:ℝ)<2*(r.choose t:ℝ)-1 := by linarith
  have cap (n : ℕ) : (g r t k n:ℝ)≤(2/(2*(r.choose t:ℝ)-1))*(n.choose t:ℝ) := by
    have num : (2*(r.choose t:ℝ)-1)*g r t k n≤2*(n.choose t:ℝ) := by
      have le : 1≤2*r.choose t := by omega
      exact_mod_cast (show (((2*r.choose t-1:ℕ):ℝ))*(g r t k n:ℝ)≤2*(n.choose t:ℝ) by
        exact_mod_cast theorem2_4 ht tr hk n)
    rw [div_mul_eq_mul_div,le_div_iff₀ den]; linarith
  simpa only [div_div,mul_comm (2*(r.choose t:ℝ)-1) (t.factorial:ℝ)] using cleanup_limsup ht tr hk cap

/-- Improved upper limit for even k and uniformity at least four. -/
theorem even_limsup {r t k : ℕ} (ht : 2≤t) (tr : t<r) (r4 : 4≤r) (hk : 2≤k) (even : Even k) :
    limsup (density r t k) atTop≤(1:ℝ)/((t.factorial:ℝ)*(r.choose t:ℝ)) := by
  have den : (0:ℝ)<r.choose t := by exact_mod_cast Nat.choose_pos tr.le
  have cap (n : ℕ) : (g r t k n:ℝ)≤(1/(r.choose t:ℝ))*(n.choose t:ℝ) := by
    rw [div_mul_eq_mul_div,le_div_iff₀ den,one_mul,mul_comm]
    exact_mod_cast theorem2_6 ht tr r4 hk even n
  simpa only [div_div,mul_comm (r.choose t:ℝ) (t.factorial:ℝ)] using cleanup_limsup ht tr hk cap

end
end BrownErdosSos
