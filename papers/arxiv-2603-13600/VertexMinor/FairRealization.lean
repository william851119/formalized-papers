import VertexMinor.FairCorrelation
import EvenDegeneracy.Random.Events

namespace VertexMinor.Fair
open Finset Matrix SimpleGraph Kernel EvenDegeneracy.Random
open scoped Classical
noncomputable section
variable {V U W : Type*} [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W]

def Realizes (G : SimpleGraph V) (u : U ↪ V) : Prop :=
  ∀H : SimpleGraph U,∃ pivots : List V,(atVertices G pivots).comap u=H

omit [Fintype U] [DecidableEq U] in
private theorem bit_at_ends (G : SimpleGraph U) (e : Pair U) :
    of_adj G e.val.out.1 e.val.out.2 = encode G e := by
  have eq : s(e.val.out.1,e.val.out.2)=e.val := e.val.out_eq
  have adj : G.Adj e.val.out.1 e.val.out.2 ↔ e.val∈G.edgeSet := by
    change s(e.val.out.1,e.val.out.2) ∈ G.edgeSet ↔ e.val∈G.edgeSet
    rw [eq]
  simp only [of_adj,encode,adj]

omit [Fintype U] [DecidableEq U] in
theorem realizes_of_surjective (e : U⊕W ≃ V) (A : SimpleGraph U) (B : SimpleGraph W) (X : U×W→F₂)
    (surj : Function.Surjective (toggles B X)) : Realizes (Blocks.assemble e A B X) (Blocks.left e) := by
  intro H
  obtain ⟨S,hS⟩ := surj (encode H-encode A)
  let seq := pivotList ((ordering S).trans (Blocks.right e))
  refine ⟨seq,(edgeCoordinates U).symm.injective ?_⟩
  funext a
  have ne : a.val.out.1≠a.val.out.2 := by
    intro same
    apply a.prop
    rw [←a.val.out_eq]
    exact Sym2.mk_isDiag_iff.mpr same
  have h := bits_after_mask e A B X S ne
  have read := congrFun hS a
  change (fun j=>X (a.val.out.1,j)) ⬝ᵥ (paddedBlock B S *ᵥ fun j=>X (a.val.out.2,j)) =
    encode H a-encode A a at read
  rw [bit_at_ends A a,read,add_sub_cancel] at h
  change encode ((atVertices (Blocks.assemble e A B X) seq).comap (Blocks.left e)) a=encode H a
  rw [←bit_at_ends]
  exact h

end
end VertexMinor.Fair
