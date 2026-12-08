import TightJoints.Varieties.Basic

namespace TightJoints.Varieties
open Curves Module
variable {K L : Type*} [Field K] {d : ℕ}

/-- A labeled tuple of varieties forms a joint when its smooth tangent
directions concatenate to an ambient basis. Taking a finset of labels
preserves the distinct copies of a variety in the paper's multisets. -/
def IsJoint (V : L → Variety K d) (p : Point d K) (e : Finset L) : Prop :=
  ∃ b : Basis (Σ l : ↥e, Fin (V l.val).dim) K (Point d K),
    ∀ l : ↥e, ∃ h : (V l.val).On p, (V l.val).SmoothAt p h ∧
      ∀ j, b ⟨l,j⟩ ∈ (V l.val).tangent p

/-- Every edge uses exactly the ambient dimension in tangent directions. -/
theorem joint_dimensions (V : L → Variety K d) (p : Point d K) (e : Finset L)
    (h : IsJoint V p e) : ∑ l∈e, (V l).dim = d := by
  classical
  obtain ⟨b,_⟩ := h
  have hdim := Module.finrank_eq_card_basis b
  rw [← e.sum_coe_sort (fun l => (V l).dim)]
  simpa only [Module.finrank_fintype_fun_eq_card,Fintype.card_fin,Fintype.card_sigma] using hdim.symm

end TightJoints.Varieties
