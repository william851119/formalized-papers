import EntropyTuran.SpectralAdjacency

namespace EntropyTuran.Spectral
open Finset Matrix Real
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj]

/-- For the adjacency matrix of a nonempty finite graph, the spectral radius
is itself the greatest real eigenvalue. -/
theorem graph_greatest_eigenvalue :
    IsGreatest (spectrum ℝ (G.adjMatrix ℝ)) (spectralRadius ℝ (G.adjMatrix ℝ)).toReal := by
  let M := G.adjMatrix ℝ
  have h : M.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr (G.isAdjMatrix_adjMatrix ℝ).symm
  obtain ⟨t,_,cap⟩ := univ.exists_max_image (fun j=>|h.eigenvalues j|) univ_nonempty
  obtain ⟨s,_,signed⟩ := univ.exists_max_image h.eigenvalues univ_nonempty
  let u := h.eigenvectorBasis t
  let x (j : V) := |u j|
  have unit : ∑j,x j^2=1 := by
    simp only [x,sq_abs,←EuclideanSpace.real_norm_sq_eq,u,h.eigenvectorBasis.orthonormal.1 t,one_pow]
  have eval : h.eigenvalues t = polynomial (G.cliqueFinset 2) 2 (fun j=>u j) := by
    rw [graph_polynomial,h.eigenvalues_eq t]
    rfl
  have lower : |h.eigenvalues t| ≤ h.eigenvalues s := by
    calc |h.eigenvalues t| ≤ polynomial (G.cliqueFinset 2) 2 x := eval ▸ polynomial_abs G _
         _ ≤ h.eigenvalues s := by
           rw [graph_polynomial]
           simpa only [unit,mul_one] using rayleigh_signed h x (fun j=>signed j (mem_univ j))
  have equal : |h.eigenvalues t|=h.eigenvalues s :=
    le_antisymm lower ((le_abs_self _).trans (cap s (mem_univ s)))
  change IsGreatest (spectrum ℝ M) (spectralRadius ℝ M).toReal
  rw [h.spectrum_real_eq_range_eigenvalues,spectralRadius_at h t (fun j=>cap j (mem_univ j)),
    ENNReal.toReal_ofReal (abs_nonneg _),equal]
  exact ⟨⟨s,rfl⟩,by rintro a ⟨j,rfl⟩; exact signed j (mem_univ j)⟩

end
end EntropyTuran.Spectral
