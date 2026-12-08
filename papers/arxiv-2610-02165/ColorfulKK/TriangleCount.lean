import ColorfulKK.TriangleEntropy
import ColorfulKK.EdgeCounts

namespace ColorfulKK
open CliquePowers CliquePowers.Entropy Finset Real Triangle
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ} (G : Graph V r)

theorem triangle_count_squared (hr : 3≤r) :
    9*(r:ℝ)*((G.cliques 3).card:ℝ)^2≤2*((r:ℝ)-2)*((G.cliques 2).card:ℝ)^3 := by
  have hR : 3≤(r:ℝ) := by exact_mod_cast hr
  by_cases ne : (G.cliques 3).Nonempty
  case neg =>
    simp only [not_nonempty_iff_eq_empty.mp ne,card_empty,Nat.cast_zero,zero_pow (by decide : 2≠0),mul_zero]
    exact mul_nonneg (by linarith) (by positivity)
  have non := Ordered.inhabited ne (G.cliques_uniform 3)
  let P : Law (Ω G) := Ordered.law non
  let T : ℝ := (G.cliques 3).card
  let m : ℝ := (G.cliques 2).card
  have posT : 0<T := Nat.cast_pos.mpr (card_pos.mpr ne)
  have posM : 0<m := Nat.cast_pos.mpr (card_pos.mpr ⟨_,G.sample_pair_edge 0 1 (by decide) non.some⟩)
  have sym := G.uniform_symmetric non
  have main := theorem1_3_nats G hr P sym
  have pair := G.pair_entropy_bound P 0 1 (by decide)
  have ent : nats P=log (6*T) := by
    simpa only [show Nat.factorial 3=6 by decide,Nat.cast_ofNat,T,P] using G.uniform_entropy non
  have bound : 2*log (6*T)≤3*log (2*m)+log (((r:ℝ)-2)/r) := by linarith
  have expBound := exp_le_exp.mpr bound
  rw [two_mul,exp_add,exp_log (by positivity),exp_add,show 3*log (2*m)=log (2*m)+log (2*m)+log (2*m) by ring,
    exp_add,exp_add,exp_log (by positivity),exp_log (div_pos (by linarith) (by linarith))] at expBound
  have scaled := (le_div_iff₀ (show 0<(r:ℝ) by linarith)).mp
    (show 6*T*(6*T)≤(2*m*(2*m)*(2*m)*((r:ℝ)-2))/r by simpa only [mul_div_assoc] using expBound)
  change 9*(r:ℝ)*T^2≤2*((r:ℝ)-2)*m^3
  linarith only [scaled]

/-- Theorem 1.2 in the source's square-root normalization. -/
theorem theorem1_2 (hr : 3≤r) :
    ((G.cliques 3).card:ℝ)≤sqrt (2*((r:ℝ)-2)/(9*r))*((G.cliques 2).card:ℝ)^(3/2:ℝ) := by
  have hR : 3≤(r:ℝ) := by exact_mod_cast hr
  have lower : 0≤2*((r:ℝ)-2)/(9*r) := div_nonneg (by linarith) (by positivity)
  have powEq : (((G.cliques 2).card:ℝ)^(3/2:ℝ))^2=((G.cliques 2).card:ℝ)^3 := by
    rw [←rpow_natCast,←rpow_mul (Nat.cast_nonneg _)]
    norm_num
  have sq : ((G.cliques 3).card:ℝ)^2≤(sqrt (2*((r:ℝ)-2)/(9*r))*((G.cliques 2).card:ℝ)^(3/2:ℝ))^2 := by
    rw [mul_pow,sq_sqrt lower,powEq,div_mul_eq_mul_div,le_div_iff₀ (by positivity : 0<(9:ℝ)*r)]
    linarith only [triangle_count_squared G hr]
  exact (sq_le_sq₀ (by positivity) (by positivity)).mp sq

end
end ColorfulKK
