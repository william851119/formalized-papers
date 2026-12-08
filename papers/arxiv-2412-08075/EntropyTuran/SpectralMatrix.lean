import Mathlib.Analysis.Matrix.Spectrum

namespace EntropyTuran.Spectral
open Finset Matrix Real WithLp
open scoped Classical InnerProductSpace ENNReal NNReal
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {M : Matrix V V ℝ}

/-- Expand the quadratic form in its real orthonormal eigenbasis. -/
theorem rayleigh_signed (h : M.IsHermitian) (x : V→ℝ) {R : ℝ} (cap : ∀j,h.eigenvalues j≤R) :
    x ⬝ᵥ (M *ᵥ x) ≤ R*∑j,x j^2 := by
  let y : EuclideanSpace ℝ V := toLp 2 x
  let B := h.eigenvectorBasis
  let T := M.toEuclideanLin
  have eig (j : V) : T (B j)=h.eigenvalues j • B j := by
    exact (ofLp_injective 2) (h.mulVec_eigenvectorBasis j)
  have af : x ⬝ᵥ (M *ᵥ x)=⟪y,T y⟫_ℝ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct,dotProduct_comm]
    rfl
  have row (j : V) : ⟪y,B j⟫_ℝ*⟪B j,T y⟫_ℝ = h.eigenvalues j*‖⟪B j,y⟫_ℝ‖^2 := by
    rw [←(isSymmetric_toEuclideanLin_iff.mpr h) (B j) y,eig j,real_inner_smul_left,real_inner_comm y (B j)]
    rw [Real.norm_eq_abs,sq_abs]
    ring
  rw [af,← B.sum_inner_mul_inner]
  simp_rw [row]
  calc
    _ ≤ ∑j,R*‖⟪B j,y⟫_ℝ‖^2 := sum_le_sum (fun j _=>mul_le_mul_of_nonneg_right
      (cap j) (sq_nonneg _))
    _ = R*‖y‖^2 := by rw [←mul_sum,B.sum_sq_norm_inner_right]
    _ = _ := by rw [EuclideanSpace.real_norm_sq_eq]

theorem rayleigh_bound (h : M.IsHermitian) (x : V→ℝ) {R : ℝ} (cap : ∀j,|h.eigenvalues j|≤R) :
    x ⬝ᵥ (M *ᵥ x) ≤ R*∑j,x j^2 :=
  rayleigh_signed h x (fun j=>(le_abs_self _).trans (cap j))

theorem spectralRadius_at (h : M.IsHermitian) (t : V)
    (dom : ∀j,|h.eigenvalues j|≤|h.eigenvalues t|) :
    spectralRadius ℝ M = ENNReal.ofReal |h.eigenvalues t| := by
  simp only [spectralRadius,h.spectrum_real_eq_range_eigenvalues]
  have nn (x : ℝ) : (‖x‖₊ : ℝ≥0∞)=ENNReal.ofReal |x| := ENNReal.coe_nnreal_eq ‖x‖₊
  apply le_antisymm
  · apply iSup_le; intro x; apply iSup_le; rintro ⟨j,rfl⟩
    rw [nn]; exact ENNReal.ofReal_le_ofReal (dom j)
  · apply le_iSup_of_le (h.eigenvalues t)
    apply le_iSup_of_le (show h.eigenvalues t∈Set.range h.eigenvalues from ⟨t,rfl⟩)
    exact (nn _).symm.le

end
end EntropyTuran.Spectral
