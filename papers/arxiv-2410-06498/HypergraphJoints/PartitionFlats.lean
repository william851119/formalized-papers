import HypergraphJoints.Frames
import Mathlib.LinearAlgebra.Dimension.OrzechProperty

namespace HypergraphJoints.Frames
open Finset Function Module
open scoped Classical
noncomputable section
variable {K I : Type*} [Field K] [DecidableEq I] {d : ℕ} (a : Fin d → I)
  (F : I → AffineSubspace K (Space K d)) (p : Space K d)

def block (i : I) : Finset (Fin d) := univ.filter fun j => a j = i

/-- Example 1.10 for a partition into blocks of any sizes. The point of incidence is fixed.
The directions span the ambient space exactly when there is no common proper hyperplane. -/
theorem partition_chart (dim : ∀ i, finrank K (F i).direction = (block a i).card) :
    HasChart (block a) F p ↔ (∀ i, p ∈ F i) ∧ (⨆ i, (F i).direction) = ⊤ := by
  rw [chart_iff _ _ _ dim]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨v,ind,has⟩
    let B := basisOfPiSpaceOfLinearIndependent ind
    have rangeSub : ∀ j, v j ∈ ⨆ i, (F i).direction := fun j =>
      (le_iSup (fun i => (F i).direction) (a j)) (has (a j) j (by simp [block]))
    apply top_unique
    rw [←B.span_eq]
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    simpa [B,coe_basisOfPiSpaceOfLinearIndependent] using rangeSub j
  · intro spans
    let X (i : I) := {j : Fin d // a j = i}
    have cardX (i : I) : Fintype.card (X i) = (block a i).card := by simp [X,block,Fintype.card_subtype]
    let B (i : I) : Basis (X i) K (F i).direction :=
      (finBasisOfFinrankEq K _ ((dim i).trans (cardX i).symm)).reindex (Fintype.equivFin _).symm
    let e : (Σ i, X i) ≃ Fin d := Equiv.sigmaFiberEquiv a
    let g (z : Σ i, X i) : Space K d := (B z.1 z.2).val
    let v := g ∘ e.symm
    have val (i : I) (j : X i) : v (e ⟨i,j⟩) = (B i j).val := by
      change g (e.symm (e ⟨i,j⟩)) = g ⟨i,j⟩
      rw [e.symm_apply_apply]
    have sub (i : I) : (F i).direction ≤ Submodule.span K (Set.range v) := by
      intro x hx
      let y : (F i).direction := ⟨x,hx⟩
      have eq := congrArg (Submodule.subtype (F i).direction) ((B i).sum_repr y)
      simp only [map_sum,map_smul] at eq
      change _ = x at eq
      rw [←eq]
      apply Submodule.sum_mem
      intro j _
      apply Submodule.smul_mem
      exact Submodule.subset_span ⟨e ⟨i,j⟩,val i j⟩
    have topLe : ⊤ ≤ Submodule.span K (Set.range v) := by rw [←spans]; exact iSup_le sub
    refine ⟨v,linearIndependent_of_top_le_span_of_card_eq_finrank topLe (by simp),?_⟩
    intro i j belongs
    have := (mem_filter.mp belongs).2
    let k : X i := ⟨j,this⟩
    change v (e ⟨i,k⟩) ∈ (F i).direction
    rw [val]
    exact (B i k).property

def pairBlock (j : Fin 6) : Fin 3 := ⟨j.val/2,by omega⟩

theorem example1_10 (planes : Fin 3 → AffineSubspace K (Space K 6)) (x : Space K 6)
    (two : ∀ i, finrank K (planes i).direction = 2) :
    HasChart (block pairBlock) planes x ↔ (∀ i, x ∈ planes i) ∧ (⨆ i, (planes i).direction) = ⊤ := by
  apply partition_chart
  intro i
  rw [two]
  fin_cases i <;> decide

end
end HypergraphJoints.Frames
