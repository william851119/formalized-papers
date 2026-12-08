import ColorfulKK.ColorOptimization
import ColorfulKK.TriangleCount

namespace ColorfulKK.ColorSizes
open Finset Real CliquePowers CliquePowers.Entropy
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ} (G : Graph V r)

/-- The two large colors on p. 38. Squaring Theorem 1.2 with the replacement
edge count 3 times the geometric mean gives this product. -/
theorem section7_1_refinement (hr : 3≤r) (u v : Fin r) (uv : u≠v)
    (big0 : count G u v 2≤count G u v 0) (big1 : count G u v 2≤count G u v 1) :
    (r:ℝ)*((G.cliques 3).card:ℝ)^2≤6*((r:ℝ)-2)*(count G u v 0:ℝ)*(count G u v 1:ℝ)*(count G u v 2:ℝ) := by
  have rpos : (3:ℝ)≤r := by exact_mod_cast hr
  by_cases live : (G.cliques 3).Nonempty
  case neg =>
    rw [not_nonempty_iff_eq_empty.mp live,card_empty,Nat.cast_zero,zero_pow (by decide : 2≠0),mul_zero]
    have : 0≤(r:ℝ)-2 := by linarith
    positivity
  let ne := Ordered.inhabited live (G.cliques_uniform 3)
  let P : Law (Triangle.Ω G) := Ordered.law ne
  let T : ℝ := (G.cliques 3).card
  let m (i : Fin 3) : ℝ := count G u v i
  have posT : 0<T := Nat.cast_pos.mpr (card_pos.mpr live)
  have ⟨lp,cap⟩ := group_entropy G u v uv P (G.uniform_symmetric ne) big0 big1
  have h0 : 0<m 0 := Nat.cast_pos.mpr (lp.trans_le big0)
  have h1 : 0<m 1 := Nat.cast_pos.mpr (lp.trans_le big1)
  have h2 : 0<m 2 := Nat.cast_pos.mpr lp
  have main := theorem1_3_nats G hr P (G.uniform_symmetric ne)
  have ent : nats P=log (6*T) := by
    simpa only [show Nat.factorial 3=6 by decide,Nat.cast_ofNat,T,P] using G.uniform_entropy ne
  change 3*nats (push P (G.pair 0 1))≤3*log 3+∑i : Fin 3,log (2*m i) at cap
  rw [Fin.sum_univ_three] at cap
  have h : log (6*T)+log (6*T)≤log 3+log 3+log 3+log (2*m 0)+log (2*m 1)+log (2*m 2)+log (((r:ℝ)-2)/r) := by linarith
  have e := exp_le_exp.mpr h
  repeat rw [exp_add] at e
  rw [exp_log (by positivity),exp_log (by norm_num : (0:ℝ)<3),exp_log (by positivity),exp_log (by positivity),exp_log (by positivity),
    exp_log (div_pos (by linarith) (by linarith))] at e
  rw [←mul_div_assoc,le_div_iff₀ (show (0:ℝ)<r by linarith)] at e
  change (r:ℝ)*T^2≤6*((r:ℝ)-2)*m 0*m 1*m 2
  linarith only [e]

end
end ColorfulKK.ColorSizes
