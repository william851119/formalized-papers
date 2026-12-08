import ColorfulKK.ThreeEntropy
import ColorfulKK.ColorCounts

namespace ColorfulKK
open CliquePowers CliquePowers.Entropy Finset Real ThreeColors
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] (G : Graph V 3)

theorem theorem3_1 : ((G.cliques 3).card:ℝ)≤sqrt (2/27)*((G.cliques 2).card:ℝ)^(3/2:ℝ) := by
  by_cases ne : (G.cliques 3).Nonempty
  case neg => rw [not_nonempty_iff_eq_empty.mp ne,card_empty,Nat.cast_zero]; positivity
  let T : ℝ := (G.cliques 3).card
  let m : ℝ := (G.cliques 2).card
  have non := Ordered.inhabited ne (G.cliques_uniform 3)
  let P := Ordered.law non
  have posT : 0<T := Nat.cast_pos.mpr (card_pos.mpr ne)
  have posM : 0<m := Nat.cast_pos.mpr (card_pos.mpr ⟨_,G.sample_pair_edge 0 1 (by decide) non.some⟩)
  have ent : nats P=log (6*T) := by
    simpa only [show Nat.factorial 3=6 by decide,Nat.cast_ofNat,T,P] using G.uniform_entropy non
  have unif := uniform_choice_bound G P (G.uniform_symmetric non)
  have edge := G.pair_entropy_bound P 0 1 (by decide)
  have bound : log (6*T)+log (6*T)+log 3≤log (2*m)+log (2*m)+log (2*m) := by linarith
  have h := exp_le_exp.mpr bound
  rw [exp_add,exp_add,exp_log (by positivity),exp_log (by norm_num),
      exp_add,exp_add,exp_log (by positivity)] at h
  have power : (m^(3/2:ℝ))^2=m^3 := by
    rw [←rpow_natCast,←rpow_mul posM.le]; norm_num
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  change T^2≤(sqrt (2/27)*m^(3/2:ℝ))^2
  rw [mul_pow,sq_sqrt (by norm_num),power]
  linarith only [h]

/-- The three classes are counted as unordered edges. This is the stronger
product bound, obtained by conditioning the ordered edge on its color. -/
theorem theorem1_1 : ((G.cliques 3).card:ℝ)≤sqrt (2*∏c : Fin 3,(G.colorEdges c).card) := by
  by_cases ne : (G.cliques 3).Nonempty
  case neg => rw [not_nonempty_iff_eq_empty.mp ne,card_empty,Nat.cast_zero]; positivity
  have non := Ordered.inhabited ne (G.cliques_uniform 3)
  let P := Ordered.law non
  let T : ℝ := (G.cliques 3).card
  let m (c : Fin 3) : ℝ := (G.colorEdges c).card
  have posT : 0<T := Nat.cast_pos.mpr (card_pos.mpr ne)
  have posM (c : Fin 3) : 0<m c := Nat.cast_pos.mpr (card_pos.mpr (color_edge_nonempty G non.some c))
  have ent : nats P=log (6*T) := by
    simpa only [show Nat.factorial 3=6 by decide,Nat.cast_ofNat,T,P] using G.uniform_entropy non
  have colors := color_pair_bound G P (G.uniform_symmetric non)
  have three := theorem3_5_nats G P (G.uniform_symmetric non)
  have logs : log (6*T)+log (6*T)≤log 3+log 3+∑c : Fin 3,log (2*m c) := by linarith
  simp only [Fin.sum_univ_three] at logs
  have h := exp_le_exp.mpr logs
  simp only [exp_add,exp_log (by positivity : 0<6*T),exp_log (by norm_num : (0:ℝ)<3),
    exp_log (mul_pos (by norm_num : (0:ℝ)<2) (posM 0)),exp_log (mul_pos (by norm_num : (0:ℝ)<2) (posM 1)),
    exp_log (mul_pos (by norm_num : (0:ℝ)<2) (posM 2))] at h
  apply le_sqrt_of_sq_le
  simp only [Fin.prod_univ_three,Nat.cast_mul]
  change T^2≤2*(m 0*m 1*m 2)
  linarith only [h]

theorem theorem1_1_squared : (G.cliques 3).card^2≤2*∏c : Fin 3,(G.colorEdges c).card := by
  have sq := (sq_le_sq₀ (Nat.cast_nonneg _) (sqrt_nonneg _)).mpr (theorem1_1 G)
  rw [sq_sqrt (by positivity)] at sq
  exact_mod_cast sq

end
end ColorfulKK
