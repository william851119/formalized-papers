import GraphPolyNormal.ProductMoments

namespace GraphPolyNormal
open Polynomial Finset
noncomputable section

private theorem centered_evaluation (P : ℝ[X]) (t : ℝ) :
    ∑k∈P.support,(mass P k:ℂ)*Complex.exp (((t*((k:ℝ)-mean P):ℝ):ℂ)*Complex.I) =
      Complex.exp (-(mean P:ℂ)*((t:ℂ)*Complex.I)) *
      (P.eval₂ Complex.ofRealHom (Complex.exp ((t:ℂ)*Complex.I)) / ((P.eval 1:ℝ):ℂ)) := by
  rw [eval₂_eq_sum,sum_def,sum_div,mul_sum]
  apply sum_congr rfl
  intro k _
  have split : (((t*((k:ℝ)-mean P):ℝ):ℂ)*Complex.I) =
      -(mean P:ℂ)*((t:ℂ)*Complex.I) + (k:ℂ)*((t:ℂ)*Complex.I) := by push_cast; ring
  rw [split,Complex.exp_add,Complex.exp_nat_mul]
  simp only [mass,Complex.ofReal_div,Complex.ofRealHom_eq_coe]
  ring

private theorem single_transform (r t : ℝ) (hr : 0≤r) :
    Complex.exp (-((1/(1+r):ℝ):ℂ)*((t:ℂ)*Complex.I))*
      ((Complex.exp ((t:ℂ)*Complex.I)+(r:ℂ))/(1+(r:ℂ))) =
        bernoulliFactor (1/(1+r)) t := by
  let b := 1/(1+r)
  let z := (t:ℂ)*Complex.I
  have den : (1+(r:ℂ))≠0 := by exact_mod_cast (by linarith : (1+r:ℝ)≠0)
  have eq₁ : (((-b*t:ℝ):ℂ)*Complex.I) = -(b:ℂ)*z := by dsimp [z]; push_cast; ring
  have eq₂ : (((((1-b)*t):ℝ):ℂ)*Complex.I) = -(b:ℂ)*z+z := by dsimp [z]; push_cast; ring
  change Complex.exp (-(b:ℂ)*z)*((Complex.exp z+r)/(1+(r:ℂ)))=bernoulliFactor b t
  rw [bernoulliFactor,eq₁,eq₂,Complex.exp_add]
  dsimp [b]
  push_cast
  field_simp
  ring

theorem coeff_characteristic_product {ι : Type*} [Fintype ι] {P : ℝ[X]} {c : ℝ} (r : ι→ℝ)
    (hc : 0<c) (hr : ∀i,0≤r i) (fac : P=C c*∏i,(X+C (r i))) (t : ℝ) :
    ∑k∈P.support,(mass P k:ℂ)*Complex.exp (((t*((k:ℝ)-mean P):ℝ):ℂ)*Complex.I) =
      ∏i,bernoulliFactor (1/(1+r i)) t := by
  let z := (t:ℂ)*Complex.I
  rw [centered_evaluation,coeff_mean_product r hc hr fac]
  have num : P.eval₂ Complex.ofRealHom (Complex.exp z) =
      (c:ℂ)*∏i,(Complex.exp z+(r i:ℂ)) := by
    rw [fac,eval₂_mul,eval₂_C,eval₂_finsetProd]
    simp
  have den : ((P.eval 1:ℝ):ℂ)=(c:ℂ)*∏i,(1+(r i:ℂ)) := by
    rw [fac,eval_mul,eval_C,eval_prod]
    push_cast
    simp
  have cc : (c:ℂ)≠0 := by exact_mod_cast hc.ne'
  change Complex.exp (-((∑i,1/(1+r i):ℝ):ℂ)*z)*
    (P.eval₂ Complex.ofRealHom (Complex.exp z)/((P.eval 1:ℝ):ℂ))=_
  rw [num,den,mul_div_mul_left _ _ cc]
  simp_rw [←single_transform _ t (hr _)]
  rw [prod_mul_distrib,prod_div_distrib,←Complex.exp_sum,←sum_mul]
  push_cast
  simp [z]

end
end GraphPolyNormal
