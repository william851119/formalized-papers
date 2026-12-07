import EmptyBoxes.TorusIntegral
import EmptyBoxes.TorusConstruction
import EmptyBoxes.UpperTheorem
import Mathlib.Analysis.Complex.ExponentialBounds

namespace EmptyBoxes
open Real Finset
noncomputable section

/-- Averaging the log losses in all coordinates selects a common grid shift. -/
theorem torus_good_shift {d : ℕ} (hd : 0<d) (B : TorusBox d) :
    ∃ j ∈ range d, (2/exp 1)^d/4 ≤ exp (∑ i, (B i).loss (j/d)) := by
  let val (j : ℕ) := ∑ i, (B i).loss (j/d)
  have dp : (0:ℝ)<d := by exact_mod_cast hd
  have logUpper : log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have each (i : Fin d) : (d:ℝ)*(log 2-1) - 2*log 2 ≤ ∑ j ∈ range d, (B i).loss (j/d) := by
    have h := (B i).grid_integral d hd
    rw [(B i).loss_integral] at h
    have len := (B i).le_one
    have l := mul_le_mul_of_nonpos_left len (by linarith : log 2-1 ≤ 0)
    have low : log 2-1-2*log 2/d ≤ (∑ j ∈ range d, (B i).loss (j/d))/d := by linarith
    have v := (le_div_iff₀ dp).mp low
    field_simp [dp.ne'] at v
    linarith
  have total := sum_le_sum (s:=univ) (fun i _ => each i)
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at total
  rw [sum_comm] at total
  obtain ⟨j,hj,top⟩ := exists_max_image (range d) val (nonempty_range_iff.mpr hd.ne')
  have htop := sum_le_sum (s:=range d) (fun k hk => top k hk)
  simp only [sum_const,card_range,nsmul_eq_mul] at htop
  have mx : (d:ℝ)*(log 2-1)-2*log 2 ≤ val j :=
    (mul_le_mul_iff_right₀ dp).mp (total.trans htop)
  refine ⟨j,hj,?_⟩
  have expo : exp ((d:ℝ)*(log 2-1)-2*log 2) = (2/exp 1)^d/4 := by
    rw [Real.exp_sub,Real.exp_nat_mul,Real.exp_sub,Real.exp_log (by norm_num : (0:ℝ)<2),
      two_mul,Real.exp_add,Real.exp_log (by norm_num : (0:ℝ)<2)]
    norm_num
  rw [←expo]
  exact Real.exp_le_exp.mpr mx

private theorem planar_torus_constant : 9*log 3 ≤ 2*(exp 1)^2*log 2 := by
  have h := Real.log_lt_log (by norm_num : (0:ℝ)<3^5) (by norm_num : (3:ℝ)^5<2^8)
  rw [Real.log_pow,Real.log_pow] at h
  norm_num at h
  have e : 2.7<exp 1 := by linarith [Real.exp_one_gt_d9]
  have h' : (72/5:ℝ) ≤ 2*(exp 1)^2 := by nlinarith [sq_nonneg (exp 1-2.7)]
  linarith [mul_le_mul_of_nonneg_right h' (Real.log_nonneg (by norm_num : (1:ℝ)≤2))]

/-- Proposition 8 on the corrected range (d≥2). The planar case follows by
projection from the three-dimensional Euclidean estimate. -/
theorem proposition8 {d n : ℕ} (hd : 2≤d) (hn : 0<n) (divis : d∣n) :
    minTorusDispersion d n ≤ 32000*(exp 1/2)^d*(d:ℝ)^3*log d/n := by
  have np : (0:ℝ)<n := by exact_mod_cast hn
  by_cases d2 : d=2
  · subst d
    obtain ⟨P,sz,_,bound⟩ := theorem2 (d:=3) (by decide) hn
    apply (torus_projection P sz (by positivity) bound).trans
    push_cast
    field_simp [np.ne']
    nlinarith [planar_torus_constant]
  · obtain ⟨m,rfl⟩ := divis
    have mp : 0<m := Nat.pos_of_mul_pos_left hn
    have mr : (0:ℝ)<m := by exact_mod_cast mp
    have dp : 0<(d:ℝ) := by exact_mod_cast (show 0<d by omega)
    obtain ⟨P,sz,_,hP⟩ := theorem2 (d:=d) (by omega) mp
    apply (shifted_bound (by omega) P (Nat.mul_le_mul_left d sz) (by positivity)
      (by positivity) hP (torus_good_shift (by omega))).trans
    push_cast
    have he := (Real.exp_pos 1).ne'
    apply le_of_eq
    rw [div_pow,div_pow]
    field_simp [dp.ne',mr.ne',he]
    ring

end
end EmptyBoxes
