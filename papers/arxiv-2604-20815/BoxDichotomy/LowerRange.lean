import BoxDichotomy.Lower

namespace BoxDichotomy
open Filter Real
open scoped Classical Topology
noncomputable section

/-- On the diagonal t=n the two-part incidence count is at most n². Thus the
lower growth estimate has no uniform threshold covering every pair (n,t). -/
theorem diagonal_lower_range {c : ℝ} (hc : 0<c) : ∀ᶠ n : ℕ in atTop,
    (z planarDirections (fun _=>n) n:ℝ) < c*n*n*log n/log (log n) := by
  have L := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have ratio := (Real.isLittleO_log_id_atTop.bound (show 0<c/2 by linarith))
  filter_upwards [L.eventually ratio,(tendsto_log_atTop.comp L).eventually_gt_atTop 0,
    L.eventually_gt_atTop 0,eventually_gt_atTop (0:ℕ)] with n small yy xx nn
  change 0<log (log n) at yy
  change 0<log n at xx
  change ‖log (log n)‖≤c/2*‖log n‖ at small
  rw [Real.norm_eq_abs,abs_of_pos yy,Real.norm_eq_abs,abs_of_pos xx] at small
  have bound : z planarDirections (fun _=>n) n ≤ n^2 := by
    apply z_le
    intro B _ _
    simpa using edgeCount_le B
  have bet : log (log n)<c*log n := by nlinarith only [small,mul_pos hc xx]
  apply (by exact_mod_cast bound : (z planarDirections (fun _=>n) n : ℝ) ≤ (n:ℝ)^2).trans_lt
  apply (lt_div_iff₀ yy).mpr
  have gain := mul_lt_mul_of_pos_left bet (show 0<(n:ℝ)^2 by positivity)
  linarith only [show (n:ℝ)^2*(c*log n)=c*n*n*log n by ring,gain]

end
end BoxDichotomy
