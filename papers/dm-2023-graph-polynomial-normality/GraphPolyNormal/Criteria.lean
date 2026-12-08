import GraphPolyNormal.Harper
import GraphPolyNormal.Reciprocals
import GraphPolyNormal.Signs

namespace GraphPolyNormal
open Polynomial Finset Filter Asymptotics
noncomputable section

/-- The root form of the criterion also allows nonintegral real factors. -/
theorem normal_of_factors {P : ℕ→ℝ[X]} {d : ℕ→ℕ} (r : (n:ℕ)→Fin (d n)→ℝ)
    (positive : ∀n i,0≤r n i) (fac : ∀n,P n=∏i,(X+C (r n i)))
    (lengths : Tendsto (fun n=>(positiveFactors (r n)).card) atTop atTop)
    (product : ∃c:ℝ,0<c ∧ ∀ᶠ n in atTop,c≤∏i∈positiveFactors (r n),r n i)
    (small : (fun n=>∑i,r n i) =o[atTop] (fun n=>((positiveFactors (r n)).card:ℝ)^2)) : Normal P :=
  harper_of_variance r positive (fun _=>1) (fun _=>zero_lt_one)
    (fun n=>by simpa only [C_1,one_mul] using fac n) (variance_of_factors r positive lengths product small)

theorem theorem1_1 (P : ℕ→ℝ[X]) (monic : ∀n,(P n).Monic) (split : ∀n,(P n).Splits)
    (natural : ∀n k,∃a:ℕ,(P n).coeff k=a) (live : ∀ᶠ n in atTop,0<nonzeroCount (P n))
    (small : (fun n=>(P n).coeff ((P n).natDegree-1)) =o[atTop]
      (fun n=>(nonzeroCount (P n):ℝ)^2)) : Normal P := by
  have ne (n k) : 0≤(P n).coeff k := by obtain ⟨a,h⟩ := natural n k; rw [h]; positivity
  apply harper_of_variance (fun n=>rootRow (P n)) (fun n=>nonneg_rootRow (monic n).ne_zero (ne n))
    (fun _=>1) (fun _=>zero_lt_one) (fun n=>by simpa only [C_1,one_mul] using monic_factorization (monic n) (split n))
  apply monic_variance P monic split natural live
  refine small.congr' ?_ (EventuallyEq.refl _ _)
  filter_upwards [live] with n h
  unfold nonzeroCount at h
  exact (nextCoeff_of_natDegree_pos (by omega)).symm

theorem theorem3_1 (P : ℕ→ℝ[X]) (unit : ∀n,(P n).coeff 0=1)
    (natural : ∀n k,∃a:ℕ,(P n).coeff k=a) (split : ∀n,(P n).Splits)
    (degree : Tendsto (fun n=>(P n).natDegree) atTop atTop)
    (small : (fun n=>(P n).coeff 1) =o[atTop] (fun n=>((P n).natDegree:ℝ)^2)) : Normal P := by
  let r n := rootRow (P n).reverse
  have row (n) := reverse_recovers_row (unit n) (split n) (natural n)
  have pos (n i) : 0<r n i := (row n).1 i
  apply harper_of_variance (fun n i=>(r n i)⁻¹) (fun n i=>(inv_pos.mpr (pos n i)).le)
    (fun n=>∏i,r n i) (fun n=>prod_pos (fun i _=>pos n i)) (fun n=>(row n).2)
  apply (reverse_variance P unit split natural degree small).congr
  intro n
  exact sum_congr rfl (fun i _=>(reciprocal_variance _ (pos n i)).symm)

theorem theorem4_1 (P : ℕ→ℝ[X]) (monic : ∀n,(P n).Monic) (split : ∀n,(P n).Splits)
    (natural : ∀n k,∃a:ℕ,(unsignedRow (P n)).coeff k=a)
    (live : ∀ᶠ n in atTop,0<nonzeroCount (P n))
    (small : (fun n=>(unsignedRow (P n)).coeff ((P n).natDegree-1)) =o[atTop]
      (fun n=>(nonzeroCount (P n):ℝ)^2)) : Normal (fun n=>unsignedRow (P n)) := by
  apply theorem1_1 _ (fun n=>unsignedRow_monic (monic n)) (fun n=>unsignedRow_splits (split n)) natural
  · simpa only [nonzeroCount,unsignedRow_degree,unsignedRow_multiplicity] using live
  · simpa only [nonzeroCount,unsignedRow_degree,unsignedRow_multiplicity] using small

end
end GraphPolyNormal
