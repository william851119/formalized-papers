import KKEntropy.QuestionEstimates
import KKEntropy.HigherHolder
import Mathlib.Analysis.MeanInequalities

namespace KKEntropy.Questions.FlatCounts
open Finset Real
open scoped Classical
noncomputable section
variable {P : Type*} [Fintype P]

/-- The normalized derivative counts at a joint in the flat-joints proof.
For dimension pattern (2,2,2) the reciprocal polynomial dimension ratio is
6!/(2!)³ = 90. For (2,1,1) it is 4!/2! = 12. -/
private theorem product_bound (b : P→Fin 3→ℝ) (nn : ∀ p i,0≤b p i)
    {C : ℝ} (cp : 0≤C) (perJoint : ∀ p, 1≤C*(Fintype.card P)*∏ i,b p i) :
    (Fintype.card P:ℝ)^2 ≤ C * ∏ i,∑ p,b p i := by
  rcases isEmpty_or_nonempty P with h|h
  · simp
  have bc := Higher.sum_local_powers (m:=3) (by decide) (fun _ : P => (1:ℝ)) b
    (C*(Fintype.card P)) (by simp) nn (by positivity) (by simpa using perJoint)
  simp only [sum_const,card_univ,nsmul_eq_mul,mul_one] at bc
  have pos : 0<(Fintype.card P:ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  apply (mul_le_mul_iff_right₀ pos).mp
  nlinarith only [bc]

/-- Joint-to-global estimate after balancing the three plane jet counts.
The capacity sums over the three incident positions of every joint. -/
theorem three_plane_totals (b : P→Fin 3→ℝ) (nn : ∀ p i,0≤b p i) {N : ℕ}
    (perJoint : ∀ p,1≤90*(Fintype.card P:ℝ)*∏i,b p i)
    (capacity : (∑ i,∑ p,b p i)≤N) :
    (Fintype.card P:ℝ)^2≤(10/3:ℝ)*(N:ℝ)^3 := by
  let z (i : Fin 3) := ∑ p,b p i
  have pos (i : Fin 3) : 0≤z i := sum_nonneg fun p _ => nn p i
  have geom := Real.geom_mean_le_arith_mean (univ : Finset (Fin 3)) (fun _ => (1:ℝ)) z
    (by simp) (by norm_num) (fun i _ => pos i)
  simp only [rpow_one,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,one_mul] at geom
  have cub := pow_le_pow_left₀ (rpow_nonneg (prod_nonneg (s:=univ) (fun i _ => pos i)) _) geom 3
  rw [rpow_inv_natCast_pow (n:=3) (prod_nonneg (fun i _ => pos i)) (by decide)] at cub
  have cap : ((∑ i,z i)/3)^3 ≤ ((N:ℝ)/3)^3 :=
    pow_le_pow_left₀ (div_nonneg (sum_nonneg (fun i _ => pos i)) (by norm_num)) (div_le_div_of_nonneg_right capacity (by norm_num)) _
  have j := product_bound b nn (C:=90) (by norm_num) perJoint
  change (Fintype.card P:ℝ)^2 ≤ 90*∏i,z i at j
  nlinarith only [j,cub,cap]

/-- Joint-to-global estimate with one plane and two line directions. The
plane capacity and the shared line capacity are counted separately. -/
theorem mixed_totals (b : P→Fin 3→ℝ) (nn : ∀ p i,0≤b p i) {N₂ N₃ : ℕ}
    (perJoint : ∀ p,1≤12*(Fintype.card P:ℝ)*∏i,b p i)
    (planes : (∑ p,b p 0)≤N₂) (lines : (∑ p,b p 1)+(∑ p,b p 2)≤N₃) :
    (Fintype.card P:ℝ)^2 ≤ 3*N₂*(N₃:ℝ)^2 := by
  let z (i : Fin 3) := ∑ p,b p i
  have pos (i : Fin 3) : 0≤z i := sum_nonneg fun p _ => nn p i
  have sqcap := pow_le_pow_left₀ (add_nonneg (pos 1) (pos 2)) lines 2
  have two : 4*z 1*z 2≤(N₃:ℝ)^2 := by nlinarith only [sqcap,sq_nonneg (z 1-z 2)]
  have masses := mul_le_mul planes two (mul_nonneg (mul_nonneg (by norm_num) (pos 1)) (pos 2)) (Nat.cast_nonneg (α:=ℝ) N₂)
  have j := product_bound b nn (C:=12) (by norm_num) perJoint
  change (Fintype.card P:ℝ)^2≤12*∏i,z i at j
  rw [Fin.prod_univ_three] at j
  change z 0 * _ ≤ _ at masses
  nlinarith only [j,masses]

end
end KKEntropy.Questions.FlatCounts
