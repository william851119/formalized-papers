import ColorfulKK.PlaneCompletion
import ColorfulKK.StabilityConclusion
import ColorfulKK.TriangleCount

namespace ColorfulKK
open CliquePowers CliquePowers.Entropy Finset Real Triangle Stability
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ} (G : Graph V r)

/-- The contrapositive used in Corollary 1.6, with the line at infinity
adjoined to the affine plane obtained from a nearly extremal law. -/
theorem projective_of_approximation (P : Law (G.Sample 3)) {ε : ℝ} (h : AffineApproximation G P ε) :
    ∃ (X : Type) (_ : Fintype X), Nonempty (ProjectiveIncidence X (r-1)) := by
  obtain ⟨I,f,H,_,_,_,_,plane,_⟩ := h
  exact ⟨I ⊕ Fin r,inferInstance,⟨projectiveCompletion H plane⟩⟩

private theorem saving_square {C s : ℝ} (lo : 1/4 ≤ C) (hs : 0≤s) (small : s≤1) :
    C^2 ≤ (1+s)*(C-s/16)^2 := by
  have one : 1 ≤ (1+s)*(1-s/4)^2 := by
    have a : 1-s/2 ≤ (1-s/4)^2 := by nlinarith [sq_nonneg (s/4)]
    nlinarith [mul_le_mul_of_nonneg_left a (by linarith : 0≤1+s),mul_nonneg hs (by linarith : 0≤1-s)]
  have e : C*(1-s/4) ≤ C-s/16 := by nlinarith [mul_le_mul_of_nonneg_right lo hs]
  have sq := pow_le_pow_left₀ (mul_nonneg (by linarith : 0≤C) (by linarith : 0≤1-s/4)) e 2
  nlinarith only [mul_le_mul_of_nonneg_right one (sq_nonneg C),
    mul_le_mul_of_nonneg_left sq (by linarith : 0≤1+s)]

theorem coefficient_quarter (hr : 3≤r) : 1/4 ≤ sqrt (2*((r:ℝ)-2)/(9*r)) := by
  have c : (3:ℝ)≤r := by exact_mod_cast hr
  apply (le_sqrt_of_sq_le _)
  apply (le_div_iff₀ (by positivity)).mpr
  linarith

/-- An entropy deficit of s natural units for uniform ordered triangles
subtracts at least s/16 from the coefficient of m^(3/2). -/
theorem count_of_uniform_gap (hr : 3≤r) {s : ℝ} (hs : 0≤s) (small : s≤1)
    (gap : ∀ ne : Nonempty (G.Sample 3), s ≤ slack G (Ordered.law ne)) :
    ((G.cliques 3).card:ℝ) ≤ (sqrt (2*((r:ℝ)-2)/(9*r))-s/16)*((G.cliques 2).card:ℝ)^(3/2:ℝ) := by
  let C := sqrt (2*((r:ℝ)-2)/(9*r))
  let m : ℝ := (G.cliques 2).card
  let T : ℝ := (G.cliques 3).card
  have c : (3:ℝ)≤r := by exact_mod_cast hr
  have lo : 1/4 ≤ C := coefficient_quarter hr
  have nonneg : 0≤C-s/16 := by linarith
  change T ≤ (C-s/16)*m^(3/2:ℝ)
  by_cases hit : (G.cliques 3).Nonempty
  case neg =>
    have zero : T=0 := by simp [T,not_nonempty_iff_eq_empty.mp hit]
    rw [zero]
    exact mul_nonneg nonneg (rpow_nonneg (Nat.cast_nonneg _) _)
  have ne := Ordered.inhabited hit (G.cliques_uniform 3)
  let P : Law (Ω G) := Ordered.law ne
  have tpos : 0<T := Nat.cast_pos.mpr (card_pos.mpr hit)
  have mpos : 0<m := Nat.cast_pos.mpr (card_pos.mpr ⟨_,G.sample_pair_edge 0 1 (by decide) ne.some⟩)
  have ent : nats P = log (6*T) := by
    simpa only [show Nat.factorial 3=6 by decide,Nat.cast_ofNat,T,P] using G.uniform_entropy ne
  have deficit : s≤slack G P := gap ne
  unfold slack at deficit
  have logarithms : s+2*log (6*T) ≤ 3*log (2*m)+log (((r:ℝ)-2)/r) := by
    linarith [G.pair_entropy_bound P 0 1 (by decide)]
  have expo := exp_le_exp.mpr logarithms
  rw [exp_add,two_mul,exp_add,exp_log (by positivity),exp_add,
    show 3*log (2*m)=log (2*m)+log (2*m)+log (2*m) by ring,exp_add,exp_add,exp_log (by positivity),
    exp_log (div_pos (by linarith) (by linarith))] at expo
  have poly : (1+s)*T^2 ≤ C^2*m^3 := by
    have coef : C^2 = 2*((r:ℝ)-2)/(9*r) := sq_sqrt (div_nonneg (by linarith) (by positivity))
    rw [coef,div_mul_eq_mul_div,le_div_iff₀ (by positivity : 0<(9:ℝ)*r)]
    have e := (le_div_iff₀ (by linarith : 0<(r:ℝ))).mp
      (show exp s*(6*T*(6*T)) ≤ (2*m*(2*m)*(2*m)*((r:ℝ)-2))/r by simpa only [mul_div_assoc] using expo)
    nlinarith only [e,mul_le_mul_of_nonneg_right (add_one_le_exp s) (by positivity : 0≤r*T^2)]
  have sq : T^2 ≤ (C-s/16)^2*m^3 := by
    apply le_of_mul_le_mul_left _ (by linarith : 0<1+s)
    calc
      _ ≤ C^2*m^3 := poly
      _ ≤ ((1+s)*(C-s/16)^2)*m^3 := mul_le_mul_of_nonneg_right (saving_square lo hs small) (by positivity)
      _ = _ := by ring
  have power : (m^(3/2:ℝ))^2 = m^3 := by
    rw [←rpow_natCast,←rpow_mul mpos.le]; norm_num
  apply (sq_le_sq₀ tpos.le (mul_nonneg nonneg (rpow_nonneg mpos.le _))).mp
  rwa [mul_pow,power]

end
end ColorfulKK
