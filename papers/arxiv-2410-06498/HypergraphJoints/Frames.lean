import HypergraphJoints.AxisGeometry
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

namespace HypergraphJoints.Frames
open Finset Function Module
open scoped Classical
noncomputable section
variable {K I : Type*} [Field K] {d : ℕ} (S : I → Finset (Fin d))
  (F : I → AffineSubspace K (Space K d)) (p : Space K d)

/-- Definition 1.8 for a selected list of flats, with the allowed coordinates of each flat. -/
def HasChart : Prop := ∃ A : Space K d ≃ᵃ[K] Space K d, A 0 = p ∧
  ∀ i, F i = (coordinateFlat K (S i)ᶜ).map A.toAffineMap

theorem forms_iff {r : ℕ} (H : Pattern d r) (L : Fin r → Type*) (F : Pattern.Flats K d L)
    (T : H.Tuple L) : H.Forms L F p T ↔ HasChart (fun e => (H.vertices e)ᶜ) (fun e => F e.1 (T e)) p := by
  simp [Pattern.Forms,HasChart]

theorem chart_iff (dims : ∀ i, finrank K (F i).direction = (S i).card) :
    HasChart S F p ↔ (∀ i, p ∈ F i) ∧ ∃ v : Fin d → Space K d,
    LinearIndependent K v ∧ ∀ i j, j ∈ S i → v j ∈ (F i).direction := by
  constructor
  · rintro ⟨A,hp,charts⟩
    refine ⟨fun i => ?_,fun j => A.linear (Pi.single j 1),?_,?_⟩
    · rw [charts,←hp]
      exact ⟨0,(coordinateSpace K _).zero_mem,rfl⟩
    · simpa [Function.comp_def,Pi.basisFun_apply] using (Pi.basisFun K (Fin d)).linearIndependent.map' A.linear.toLinearMap A.linear.ker
    · intro i j hj
      rw [charts,AffineSubspace.map_direction,Submodule.toAffineSubspace_direction]
      refine ⟨Pi.single j 1,?_,rfl⟩
      intro t ht
      have ne : t ≠ j := fun eq => (mem_compl.mp ht) (eq.symm ▸ hj)
      simp [ne]
  · rintro ⟨belongs,v,ind,has⟩
    let B := basisOfPiSpaceOfLinearIndependent ind
    let A := B.equivFun.symm.toAffineEquiv.trans (AffineEquiv.constVAdd K _ p)
    have origin : A 0 = p := by simp [A]
    refine ⟨A,origin,fun i => ?_⟩
    have sub : (coordinateFlat K (S i)ᶜ).map A.toAffineMap ≤ F i := by
      rintro _ ⟨x,hx,rfl⟩
      have sum : (∑ j, x j • B j) ∈ (F i).direction := by
        apply Submodule.sum_mem
        intro j _
        by_cases h : j ∈ S i
        · apply (F i).direction.smul_mem
          simpa [B,coe_basisOfPiSpaceOfLinearIndependent] using has i j h
        · rw [show x j = 0 from hx j (mem_compl.mpr h),zero_smul]
          exact (F i).direction.zero_mem
      have inside := AffineSubspace.vadd_mem_of_mem_direction sum (belongs i)
      change p + B.equivFun.symm x ∈ F i
      rw [Basis.equivFun_symm_apply,add_comm]
      exact inside
    have dir : ((coordinateFlat K (S i)ᶜ).map A.toAffineMap).direction = (F i).direction := by
      apply Submodule.eq_of_le_of_finrank_eq (AffineSubspace.direction_le sub)
      rw [dims,AffineSubspace.map_direction,Submodule.toAffineSubspace_direction]
      apply (LinearEquiv.finrank_map_eq A.linear (coordinateSpace K (S i)ᶜ)).trans
      rw [coordinate_finrank,card_compl,Fintype.card_fin,
        Nat.sub_sub_self (by simpa using card_le_univ (S i))]
    apply AffineSubspace.ext_of_direction_eq dir.symm
    exact ⟨p,belongs i,0,(coordinateSpace K _).zero_mem,origin⟩

/-- Example 1.9, for either the monochromatic or the distinctly colored choice of lines. -/
theorem example1_9 (lines : Fin d → AffineSubspace K (Space K d))
    (one : ∀ i, finrank K (lines i).direction = 1) :
    HasChart (fun i => {i}) lines p ↔ (∀ i, p ∈ lines i) ∧ ∃ v : Fin d → Space K d,
      LinearIndependent K v ∧ ∀ i, v i ∈ (lines i).direction := by
  simpa using chart_iff (fun i => {i}) lines p (by simpa using one)

end
end HypergraphJoints.Frames
