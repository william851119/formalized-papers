import TightJoints.EntropyMultiplicity
import Mathlib.Analysis.MeanInequalities

namespace TightJoints.Multiplicity
open Finset Real
open scoped Classical
noncomputable section
variable {P V I : Type*} [Fintype V] [Fintype P] [Fintype I]

/-- The weighted arithmetic-geometric mean step in Theorem 6.6. Marginals
of zero contribute a factor one to the multiplicative objective. -/
theorem allocation_amgm (s : ℕ) (sp : 0<s) (w b : V→ℝ)
    (wpos : ∀ v,0≤w v) (bpos : ∀ v,0≤b v) (total : ∑ v,w v=s) :
    (∏ v,(w v)^(-w v/(s:ℝ)))*(∏ v,(b v)^(w v))^((s:ℝ)⁻¹) ≤ (∑ v,b v)/(s:ℝ) := by
  have pos : (0:ℝ)<s := Nat.cast_pos.mpr sp
  have norm : (∑ v,w v/(s:ℝ))=1 := by simp only [div_eq_mul_inv,←sum_mul,total,mul_inv_cancel₀ pos.ne']
  have bound := geom_mean_le_arith_mean_weighted univ (fun v => w v/(s:ℝ)) (fun v => b v/w v)
    (fun v _ => div_nonneg (wpos _) pos.le) norm (fun v _ => div_nonneg (bpos _) (wpos _))
  have factor (v : V) : w v^(-w v/(s:ℝ)) * (b v^w v)^((s:ℝ)⁻¹) = (b v/w v)^(w v/(s:ℝ)) := by
    rw [←rpow_mul (bpos _),div_rpow (bpos _) (wpos _),neg_div,rpow_neg (wpos _)]
    simp only [div_eq_mul_inv,mul_comm]
  have right (v : V) : (w v/(s:ℝ))*(b v/w v) ≤ b v/(s:ℝ) := by
    rcases (wpos v).eq_or_lt with z|h
    · simp [←z,div_nonneg (bpos _) pos.le]
    · apply le_of_eq
      field_simp
  rw [←Real.finsetProd_rpow univ (fun v => b v^w v) (fun v _ => rpow_nonneg (bpos _) _) _,
    ←prod_mul_distrib]
  simp_rw [factor]
  refine bound.trans ?_
  simpa only [div_eq_mul_inv,sum_mul] using sum_le_sum (s:=univ) (fun v _ => right v)

/-- Group the class scale factors using the fixed number of vertices from
each class in every edge of the joint hypergraph. -/
theorem scaled_product (kind : V→I) (m : I→ℕ) (scale : I→ℝ) (positive : ∀ i,0<scale i)
    (w b : V→ℝ) (bpos : ∀ v,0≤b v)
    (mass : ∀ i,(∑ v∈univ.filter (fun v => kind v=i),w v)=m i) :
    (∏ v,(scale (kind v)*b v)^(w v)) = (∏ i,(scale i)^(m i)) * (∏ v,b v^(w v)) := by
  simp_rw [mul_rpow (positive _).le (bpos _)]
  rw [prod_mul_distrib]
  congr 1
  calc
    _ = ∏ i,∏ v∈univ.filter (fun v => kind v=i),(scale (kind v))^(w v) :=
      (prod_fiberwise_of_maps_to (s:=univ) (fun v _ => mem_univ (kind v)) _).symm
    _ = ∏ i,∏ v∈univ.filter (fun v => kind v=i),(scale i)^(w v) := by
      apply prod_congr rfl
      intro i _
      exact prod_congr rfl fun v hv => by rw [(mem_filter.mp hv).2]
    _ = ∏ i,(scale i)^(m i) := by simp only [←rpow_sum_of_pos (positive _),mass,rpow_natCast]

/-- Multiplicity weight used for each joint in the handicap argument. -/
def jointWeight (s : ℕ) (ν : ℝ) := ν^((s:ℝ)/((s:ℝ)-1))

theorem weight_root (s : ℕ) (large : 1<s) {ν : ℝ} (pos : 0<ν) :
    ν * (jointWeight s ν)^((s:ℝ)⁻¹)=jointWeight s ν := by
  have hs : (1:ℝ)<s := by exact_mod_cast large
  rw [jointWeight,←rpow_mul pos.le]
  conv_lhs => lhs; rw [←rpow_one ν]
  rw [←rpow_add pos]
  congr 1
  field_simp [ne_of_gt (sub_pos.mpr hs),(zero_lt_one.trans hs).ne']
  ring

end
end TightJoints.Multiplicity
