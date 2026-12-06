import Kakeya.Hasse
import Mathlib.FieldTheory.Finite.Polynomial
import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv

namespace Kakeya
open MvPolynomial
open scoped Classical
noncomputable section
universe u
variable {F : Type u} {σ : Type*} [Field F] [Fintype σ]

private def coordinate (A : (σ → F) →ᵃ[F] (σ → F)) (j : σ) : Poly σ F :=
  C (A 0 j) + ∑ i, C (A.linear (Pi.single i 1) j) * X i

private theorem coordinate_eval (A : (σ → F) →ᵃ[F] (σ → F)) (p : σ → F) (j : σ) :
    eval p (coordinate A j) = A p j := by
  classical
  have vec : (∑ i, p i • (Pi.single i (1:F) : σ → F)) = p := by
    funext k
    simp [Finset.sum_apply,Pi.single_apply,Pi.smul_apply]
  have linear := congrArg (fun v ↦ A.linear v j) vec
  simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at linear
  have affine := congrFun (A.map_vadd (0 : σ → F) p) j
  change A (p+0) j = A.linear p j+A 0 j at affine
  simp only [add_zero] at affine
  simp only [coordinate,map_add,map_sum,map_mul,eval_C,eval_X]
  rw [affine,← linear,add_comm]
  congr 1
  exact Finset.sum_congr rfl (fun _ _ ↦ mul_comm ..)

private def pullback (A : (σ → F) →ᵃ[F] (σ → F)) : Poly σ F →ₐ[F] Poly σ F := aeval (coordinate A)

private theorem eval_pullback (A : (σ → F) →ᵃ[F] (σ → F)) (p : σ → F) :
    (eval p).comp (pullback A).toRingHom = eval (A p) := by
  apply MvPolynomial.ringHom_ext
  · intro c
    simp [pullback]
  · intro j
    simp [pullback,coordinate_eval]

private theorem degree_coordinate (A : (σ → F) →ᵃ[F] (σ → F)) (j : σ) : (coordinate A j).totalDegree ≤ 1 := by
  apply (totalDegree_add ..).trans (max_le (by simp) ?_)
  apply totalDegree_finsetSum_le
  intro i _
  exact (totalDegree_mul ..).trans (by simp)

private theorem bounded_grid_zero [Fintype F] (f : Poly σ F) (h : ∀ p, eval p f=0)
    (d : f ∈ restrictDegree σ F (Fintype.card F-1)) : f=0 := by
  let e : σ ≃ ULift.{u} (Fin (Fintype.card σ)) := (Fintype.equivFin σ).trans Equiv.ulift.symm
  apply (renameEquiv F e).injective
  rw [map_zero,renameEquiv_apply]
  apply MvPolynomial.eq_zero_of_eval_eq_zero _ F
  · intro x; rw [eval_rename]; exact h _
  · apply (mem_restrictDegree_iff_sup ..).mpr
    intro j
    obtain ⟨i,rfl⟩ := e.surjective j
    rw [← degreeOf_def,degreeOf_rename_of_injective e.injective,degreeOf_def]
    exact (mem_restrictDegree_iff_sup ..).mp d i

private theorem inverse_pullback [Fintype F] (A : (σ → F) ≃ᵃ[F] (σ → F)) :
    (pullback A.toAffineMap).comp (pullback A.symm.toAffineMap) = AlgHom.id F (Poly σ F) := by
  ext1 j
  simp only [AlgHom.comp_apply,AlgHom.id_apply]
  rw [show pullback A.symm.toAffineMap (X j) = coordinate A.symm.toAffineMap j by simp [pullback]]
  apply sub_eq_zero.mp
  apply bounded_grid_zero
  · intro p
    have ev := DFunLike.congr_fun (eval_pullback A.toAffineMap p) (coordinate A.symm.toAffineMap j)
    change eval p (pullback A.toAffineMap _) = eval (A p) _ at ev
    rw [map_sub,eval_X,ev,coordinate_eval]
    simp
  · apply (mem_restrictDegree_iff_sup ..).mpr
    intro k
    have d : (pullback A.toAffineMap (coordinate A.symm.toAffineMap j)).totalDegree ≤ 1 := by
      simp only [coordinate,map_add,map_sum,map_mul]
      apply (totalDegree_add ..).trans (max_le (by simp [pullback]) ?_)
      apply totalDegree_finsetSum_le
      intro i _
      apply (totalDegree_mul ..).trans
      simpa [pullback] using degree_coordinate A.toAffineMap i
    have hd := (totalDegree_sub (pullback A.toAffineMap (coordinate A.symm.toAffineMap j)) (X j)).trans (max_le d (by simp))
    have q := Fintype.one_lt_card_iff_nontrivial.mpr (inferInstance : Nontrivial F)
    apply le_trans _ (show 1 ≤ Fintype.card F-1 by omega)
    exact (degreeOf_le_totalDegree _ _).trans hd

/-- The change of variables associated to an actual invertible affine map. -/
def affinePullback [Fintype F] (A : (σ → F) ≃ᵃ[F] (σ → F)) : Poly σ F ≃ₐ[F] Poly σ F :=
  AlgEquiv.ofAlgHom (pullback A.toAffineMap) (pullback A.symm.toAffineMap)
    (inverse_pullback A) (inverse_pullback A.symm)

/-- Proposition 6. Multiplicity is invariant under every invertible affine transformation. -/
theorem affine_multiplicity [Fintype F] (A : (σ → F) ≃ᵃ[F] (σ → F)) (p : σ → F) (m : ℕ) (f : Poly σ F) :
    Vanishes m p (affinePullback A f) ↔ Vanishes m (A p) f :=
  vanishes_change_coordinates (affinePullback A) p (A p) (eval_pullback A.toAffineMap p) m f

end
end Kakeya
