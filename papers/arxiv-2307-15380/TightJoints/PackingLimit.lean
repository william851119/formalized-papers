import TightJoints.MultiplicityConstants
import TightJoints.SetTheory.BlowupRatio
import KKEntropy.PartialAsymptotic

namespace TightJoints.Extremizer
open SetTheory Multiplicity Filter Finset Real
open scoped Classical Topology
noncomputable section
variable {r : ℕ} (k m : Fin r→ℕ)

/-- Total degree of class i in the sharpness construction with M hyperplanes. -/
def classDegree (d k m M : ℕ) := m*k.factorial*(d-k).factorial*M.choose (d-k)

private theorem choose_limit (b : ℕ) :
    Tendsto (fun M : ℕ => (M.choose b:ℝ)/(M:ℝ)^b) atTop (𝓝 (1/(b.factorial:ℝ))) := by
  simpa only [Function.comp_def,CliquePowers.realChoose_natCast] using
    (KKEntropy.Questions.sharp_coefficient b).comp (tendsto_natCast_atTop_atTop (R:=ℝ))

private theorem class_limit (d k m : ℕ) :
    Tendsto (fun M : ℕ => (classDegree d k m M:ℝ)/(M:ℝ)^(d-k))
      atTop (𝓝 ((m:ℝ)*k.factorial)) := by
  have h := (choose_limit (d-k)).const_mul ((m:ℝ)*k.factorial*(d-k).factorial)
  have hfac : ((d-k).factorial:ℝ)≠0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [show (m:ℝ)*k.factorial*(d-k).factorial*(1/(d-k).factorial)=(m:ℝ)*k.factorial by field_simp] at h
  simpa only [classDegree,Nat.cast_mul,mul_div_assoc] using h

private theorem leading_joint (d s : ℕ) (large : 1<s) :
    1/(d.factorial:ℝ)*jointWeight s d.factorial=(d.factorial:ℝ)^(((s:ℝ)-1)⁻¹) := by
  have ss : 1<(s:ℝ) := by exact_mod_cast large
  have fp : (0:ℝ)<d.factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have ex : (s:ℝ)/((s:ℝ)-1)=1+((s:ℝ)-1)⁻¹ := by field_simp [(sub_pos.mpr ss).ne']; ring
  rw [jointWeight,ex,Real.rpow_add fp,Real.rpow_one]
  field_simp

def packingRatio (M : ℕ) : ℝ :=
  let d := dimension k m
  let s := order m
  ((M.choose d:ℝ)*jointWeight s d.factorial)/
    (∏i,(classDegree d (k i) (m i) M:ℝ)^(m i))^(((s:ℝ)-1)⁻¹)

private theorem small_dimension (mp : ∀i,0<m i) (i : Fin r) : k i≤dimension k m := calc
  k i ≤ k i*m i := Nat.le_mul_of_pos_right _ (mp i)
  _ ≤ _ := single_le_sum (f:=fun j=>k j*m j) (fun _ _=>Nat.zero_le _) (mem_univ i)

/-- The lower ratio from the d!-packing converges to the sharp constant. -/
theorem packingRatio_tendsto (large : 1<order m) (mp : ∀i,0<m i) :
    Tendsto (packingRatio k m) atTop (𝓝 (sharpConstant (dimension k m) (order m) k m)) := by
  let d := dimension k m
  let s := order m
  let a := ((s:ℝ)-1)⁻¹
  let B := ∏i,((m i:ℝ)*(k i).factorial)^(m i)
  have bp : 0<B := prod_pos fun i _ => pow_pos
    (mul_pos (Nat.cast_pos.mpr (mp i)) (Nat.cast_pos.mpr (Nat.factorial_pos _))) _
  have D : Tendsto (fun M : ℕ => ∏i,((classDegree d (k i) (m i) M:ℝ)/(M:ℝ)^(d-k i))^(m i)) atTop (𝓝 B) :=
    tendsto_finsetProd _ fun i _ => (class_limit d (k i) (m i)).pow _
  have N := (choose_limit d).mul_const (jointWeight s d.factorial)
  rw [leading_joint d s large] at N
  have L := N.div (D.rpow_const (p:=a) (.inl bp.ne')) (rpow_pos_of_pos bp a).ne'
  have c : (d.factorial:ℝ)^a/B^a=sharpConstant d s k m := by
    rw [←Real.div_rpow (Nat.cast_nonneg _) bp.le]
    simp only [B,sharpConstant,a,mul_pow]
  rw [c] at L
  apply L.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with M hM
  have Mp : 0<(M:ℝ) := Nat.cast_pos.mpr hM
  have exp : ((s-1:ℕ):ℝ)=(s:ℝ)-1 := by rw [Nat.cast_sub (by omega : 1≤s),Nat.cast_one]
  have den (M : ℕ) : (∏i,((M:ℝ)^(d-k i))^(m i))=((M:ℝ)^d)^(s-1) := by
    simp only [←pow_mul,prod_pow_eq_pow_sum]
    rw [sum_face_degrees (small_dimension k m mp) (by omega : 0<order m)]
  have raw : 0≤∏i,(classDegree d (k i) (m i) M:ℝ)^(m i) :=
    prod_nonneg (fun _ _ => by positivity)
  dsimp only [packingRatio] at *
  change (M.choose d:ℝ)/(M:ℝ)^d*jointWeight s d.factorial/
    (∏i,((classDegree d (k i) (m i) M:ℝ)/(M:ℝ)^(d-k i))^(m i))^a=_
  simp only [div_pow,prod_div_distrib,den]
  rw [Real.div_rpow raw (by positivity)]
  have cancel : (((M:ℝ)^d)^(s-1))^a=(M:ℝ)^d := by
    dsimp only [a]; rw [←exp,Real.pow_rpow_inv_natCast (by positivity) (by omega : s-1≠0)]
  rw [cancel]
  change _ = (M.choose d:ℝ)*jointWeight s d.factorial/(∏i,(classDegree d (k i) (m i) M:ℝ)^(m i))^a
  field_simp [(pow_pos Mp d).ne']

/-- A candidate constant valid on all sufficiently large extremizing
configurations is at least the value in Theorem 6.3. -/
theorem sharp_of_eventual_bound {C : ℝ} (large : 1<order m) (mp : ∀i,0<m i)
    (bound : ∀ᶠ M : ℕ in atTop,
      (M.choose (dimension k m):ℝ)*jointWeight (order m) (dimension k m).factorial ≤
      C*(∏i,(classDegree (dimension k m) (k i) (m i) M:ℝ)^(m i))^(((order m:ℝ)-1)⁻¹)) :
    sharpConstant (dimension k m) (order m) k m ≤ C := by
  apply le_of_tendsto (packingRatio_tendsto k m large mp)
  filter_upwards [bound,eventually_ge_atTop (dimension k m)] with M upper largeM
  have dp (i : Fin r) : 0<classDegree (dimension k m) (k i) (m i) M :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (mp i) (Nat.factorial_pos _)) (Nat.factorial_pos _))
      (Nat.choose_pos (Nat.le_trans (Nat.sub_le _ _) largeM))
  exact (div_le_iff₀ (rpow_pos_of_pos (prod_pos (fun i _ => pow_pos (Nat.cast_pos.mpr (dp i)) _)) _)).mpr upper

end
end TightJoints.Extremizer
