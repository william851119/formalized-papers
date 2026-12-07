import AlmostNets.Perturbed
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Analysis.Complex.Basic

namespace AlmostNets
open Matrix Finset
open scoped Classical
noncomputable section
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

theorem rank_factorization {F : Type*} [Field F] (A : Matrix ι κ F) :
    ∃ (U : Matrix ι (Fin A.rank) F) (V : Matrix (Fin A.rank) κ F), A=U*V := by
  classical
  let S := Submodule.span F (Set.range A.col)
  let v (j : κ) : S := ⟨A.col j,Submodule.subset_span ⟨j,rfl⟩⟩
  have dim : Module.finrank F S=A.rank := A.rank_eq_finrank_span_cols.symm
  let b := (Module.finBasis F S).reindex (finCongr dim)
  refine ⟨Matrix.of fun i t ↦ (b t).val i,Matrix.of fun t j ↦ b.repr (v j) t,?_⟩
  ext i j
  have h := congrArg (fun x : S ↦ x.val i) (b.sum_repr (v j))
  simpa only [Matrix.mul_apply,Matrix.of_apply,Submodule.coe_sum,Finset.sum_apply,
    Submodule.coe_smul,Pi.smul_apply,smul_eq_mul,mul_comm] using h.symm

/-- The rank over ℝ of the entrywise real part of a complex matrix is bounded
by twice its complex rank, as used before invoking the perturbed identity bound. -/
theorem real_part_rank (A : Matrix ι κ ℂ) :
    (A.map Complex.re).rank ≤ 2*A.rank := by
  classical
  obtain ⟨U,V,fac⟩ := rank_factorization A
  let L : Matrix ι (Fin A.rank ⊕ Fin A.rank) ℝ := Matrix.of fun i ↦
    Sum.elim (fun t ↦ (U i t).re) (fun t ↦ (U i t).im)
  let T : Matrix (Fin A.rank ⊕ Fin A.rank) κ ℝ := Matrix.of fun t j ↦
    Sum.elim (fun r ↦ (V r j).re) (fun r ↦ -(V r j).im) t
  have h : A.map Complex.re=L*T := by
    ext i j
    have e := congrFun (congrFun fac i) j
    simp [Matrix.mul_apply,Matrix.map_apply,e,Complex.mul_re,Complex.re_sum,
      Fintype.sum_sum_type,L,T,Finset.sum_add_distrib,sub_eq_add_neg]
  rw [h]
  simpa [two_mul] using (Matrix.rank_mul_le_left L T).trans L.rank_le_card_width

/-- The real symmetric perturbed identity inequality in the form used on p. 8. -/
theorem real_perturbed_identity (A : Matrix ι ι ℝ) (δ : ℝ)
    (hδ : 0<δ) (small : δ≤1/2) (large : 1≤(Fintype.card ι:ℝ)*δ^2)
    (symm : A.IsSymm) (diag : ∀ i, A i i=1)
    (off : ∀ i j, i≠j → |A i j|≤δ) :
    (Real.log 2/32)*((δ^2)⁻¹*Real.log (Fintype.card ι)/Real.log ((δ^2)⁻¹))≤A.rank := by
  classical
  obtain ⟨U,V,fac⟩ := rank_factorization A
  let X := U.map Complex.ofReal
  let Z := V.map Complex.ofReal
  have f (i j : ι) : (X*Z) i j=(A i j : ℂ) := by
    simp [X,Z,Matrix.mul_apply,congrFun (congrFun fac i) j]
  have h : (X*Z).IsHermitian := by
    ext i j
    simp only [Matrix.conjTranspose_apply,f,Complex.star_def,Complex.conj_ofReal]
    exact congrArg Complex.ofReal (congrFun (congrFun symm i) j)
  have r := perturbed_factor X Z δ hδ small large h (fun i ↦ by simp [f,diag])
    (fun i j ne ↦ by simpa [f,Real.norm_eq_abs] using off i j ne)
  simpa using r

end
end AlmostNets
