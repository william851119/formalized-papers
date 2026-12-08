import GraphPolyNormal.CoefficientProduct
import GraphPolyNormal.LevyTransfer
import GraphPolyNormal.LatticeVariance
import GraphPolyNormal.BernoulliArray

namespace GraphPolyNormal
open Polynomial Finset Filter
open scoped Topology
noncomputable section

private theorem var_root (r : ℝ) (hr : 0≤r) : bernoulliVar (1/(1+r))=r/(1+r)^2 := by
  have pos : 0<1+r := by linarith
  unfold bernoulliVar
  field_simp
  ring

/-- The sufficiency direction of the real-root criterion used in Section 2. -/
theorem harper_of_variance {P : ℕ→Polynomial ℝ} {d : ℕ→ℕ}
    (r : (n:ℕ)→Fin (d n)→ℝ) (positive : ∀n i,0≤r n i)
    (c : ℕ→ℝ) (hc : ∀n,0<c n) (fac : ∀n,P n=C (c n)*∏i,(X+C (r n i)))
    (diverges : Tendsto (fun n=>∑i,r n i/(1+r n i)^2) atTop atTop) : Normal P := by
  let b (n : ℕ) (i : Fin (d n)) := 1/(1+r n i)
  have vlo (n i) : 0≤b n i := by
    have hr := positive n i
    dsimp [b]
    positivity
  have vhi (n i) : b n i≤1 := by
    apply (div_le_one (by linarith [positive n i] : 0<1+r n i)).mpr
    linarith [positive n i]
  have eq (n) : (∑i,bernoulliVar (b n i))=∑i,r n i/(1+r n i)^2 :=
    sum_congr rfl (fun i _=>var_root _ (positive n i))
  have grows : Tendsto (fun n=>∑i,bernoulliVar (b n i)) atTop atTop := by
    simpa only [eq] using diverges
  have v (n) : variance (P n)=∑i,bernoulliVar (b n i) :=
    coeff_variance_product _ (hc n) (positive n) (fac n)
  have vp : ∀ᶠ n in atTop,0<variance (P n) := by
    simpa only [v] using grows.eventually_gt_atTop 0
  have massPos n := coeff_mass_nonneg _ (hc n) (positive n) (fac n)
  apply normal_of_characteristics massPos
    (fun n=>coeff_mass_sum _ (row_eval_positive _ (hc n) (positive n) (fac n)).ne') vp
  intro t
  refine (bernoulli_array_limit b vlo vhi grows t).congr' (Eventually.of_forall (fun n=>?_))
  change (∏i,bernoulliFactor (1/(1+r n i)) (t/Real.sqrt (∑j,bernoulliVar (b n j)))) =
    MeasureTheory.charFun (rowMeasure (P n)) t
  rw [row_characteristic _ (massPos n),←v n,←coeff_characteristic_product _ (hc n) (positive n) (fac n)]
  apply sum_congr rfl
  intro k _
  unfold standardized
  rw [show t/Real.sqrt (variance (P n))*((k:ℝ)-mean (P n)) =
      t*(((k:ℝ)-mean (P n))/Real.sqrt (variance (P n))) by ring]

/-- Theorem A. With normalized coefficient weights, asymptotic normality is
equivalent to divergence of the variance computed from the roots. -/
theorem harper {P : ℕ→Polynomial ℝ} {d : ℕ→ℕ}
    (r : (n:ℕ)→Fin (d n)→ℝ) (positive : ∀n i,0≤r n i)
    (c : ℕ→ℝ) (hc : ∀n,0<c n) (fac : ∀n,P n=C (c n)*∏i,(X+C (r n i))) :
    Normal P ↔ Tendsto (fun n=>∑i,r n i/(1+r n i)^2) atTop atTop := by
  refine ⟨fun h=>(variance_diverges h).congr' (Eventually.of_forall (fun n=>?_)),
    harper_of_variance r positive c hc fac⟩
  rw [coeff_variance_product _ (hc n) (positive n) (fac n)]
  exact sum_congr rfl (fun i _=>var_root _ (positive n i))

end
end GraphPolyNormal
