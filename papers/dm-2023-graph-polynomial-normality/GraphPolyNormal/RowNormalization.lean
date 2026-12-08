import GraphPolyNormal.CoefficientMoments

namespace GraphPolyNormal
open Polynomial
noncomputable section

/-- Normalizing each finite positive row to have total one leaves the
coefficient distribution in Definition 1.1 unchanged. -/
theorem rescale_mass (P : ℝ[X]) {c : ℝ} (hc : c≠0) (k : ℕ) :
    mass (C c*P) k=mass P k := by
  simp only [mass,coeff_C_mul,eval_mul,eval_C,mul_div_mul_left _ _ hc]

private theorem rescale_support (P : ℝ[X]) {c : ℝ} (hc : c≠0) : (C c*P).support=P.support := by
  ext k; simp [mem_support_iff,coeff_C_mul,hc]

theorem rescale_normal (P : ℕ→ℝ[X]) (c : ℕ→ℝ) (hc : ∀n,c n≠0) :
    Normal (fun n=>C (c n)*P n) ↔ Normal P := by
  unfold Normal variance mean coefficientCDF
  simp only [rescale_support _ (hc _),rescale_mass _ (hc _)]

theorem row_normalization (P : ℝ[X]) (pos : 0<P.eval 1) :
    let Q := C (P.eval 1)⁻¹*P
    Q.eval 1=1 ∧ ∀ k,mass Q k=mass P k := by
  refine ⟨?_,rescale_mass _ (inv_ne_zero pos.ne')⟩
  simp [pos.ne']

end
end GraphPolyNormal
