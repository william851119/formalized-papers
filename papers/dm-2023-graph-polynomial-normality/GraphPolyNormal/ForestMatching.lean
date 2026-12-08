import GraphPolyNormal.LeafExpansion
import GraphPolyNormal.MatchingDelete
import Mathlib.Tactic.FieldSimp

namespace GraphPolyNormal.ForestDet
open Finset Matrix Polynomial
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Expanding the determinant at a leaf gives the matching recurrence.
The two diagonal factors at the ends of each edge have product t. -/
theorem matching_minor (G : SimpleGraph V) (d : V→ℝ) (t : ℝ) (ht : t≠0)
    (weights : ∀{x y},G.Adj x y→d x*d y=t)
    (sparse : ∀S : Finset V,S.Nonempty → ∃v∈S,(Match.nbrs G S v).card≤1)
    (S : Finset V) : minor (matrix G d) S =
      (∏x∈S,d x)*(Match.on G S).eval (-1/t) := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl|nonempty
    · have emptyInd : G.lineGraph.IsIndepSet (∅ : Set ↥G.edgeSet) := by
        intro x hx; simp at hx
      simp [minor,Match.on,Match.edgesOn,indepOn,independentSets]
      rw [filter_singleton]
      simp [emptyInd]
    obtain ⟨v,hv,small⟩ := sparse S nonempty
    let T := S.erase v
    have st : T⊂S := erase_ssubset hv
    have prodV : d v*(∏i∈T,d i)=∏i∈S,d i := mul_prod_erase _ d hv
    rcases (Match.nbrs G S v).eq_empty_or_nonempty with empty|⟨w,hit⟩
    · have no (j) (hj : j∈S) : ¬G.Adj v j := by
        intro adj
        have m : j∈Match.nbrs G S v := mem_filter.mpr ⟨hj,adj⟩
        simp [empty] at m
      haveI : IsEmpty ↥(Match.nbrs G S v) := ⟨fun i=>by have h := i.prop; simp [empty] at h⟩
      rw [minor_row _ hv (fun j hj jv=>by simp [matrix,Ne.symm jv,no j hj]),
        Match.delete G hv,Fintype.sum_empty,mul_zero,add_zero,ih T st,←prodV]
      simp [matrix,mul_assoc,T]
    · obtain ⟨hw,adj⟩ := mem_filter.mp hit
      have only : ∀u∈S,G.Adj v u→u=w := fun u hu m=>card_le_one.mp small u (mem_filter.mpr ⟨hu,m⟩) w hit
      letI : Unique ↥(Match.nbrs G S v) := ⟨⟨⟨w,hit⟩⟩,fun i=>Subtype.ext (card_le_one.mp small _ i.prop w hit)⟩
      have wt : w∈T := mem_erase.mpr ⟨adj.ne.symm,hw⟩
      have smallT : T.erase w⊂S := (erase_ssubset wt).trans st
      have prodW : d w*(∏i∈T.erase w,d i)=∏i∈T,d i := mul_prod_erase _ d wt
      rw [leaf_expansion G d hv hw adj only,Match.delete G hv,Fintype.sum_unique]
      change d v*minor (matrix G d) T-minor (matrix G d) (T.erase w) =
        (∏i∈S,d i)*((Match.on G T)+X*Match.on G (T.erase w)).eval (-1/t)
      rw [ih T st,ih _ smallT,eval_add,eval_mul,eval_X,←prodV,←prodW,←weights adj]
      have nonzero : d v*d w≠0 := (weights adj) ▸ ht
      obtain ⟨left,right⟩ := mul_ne_zero_iff.mp nonzero
      field_simp [left,right]
      ring

end
end GraphPolyNormal.ForestDet
