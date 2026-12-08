import EdgeInducibility.Counts
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Instances.Real.Lemmas

namespace EdgeInducibility
open Finset Real SimpleGraph Set
open scoped Classical Topology
noncomputable section
variable {V : Type*} [Fintype V]

theorem fractional_attained (G : SimpleGraph V) :
    ∃ x : V → ℝ, FractionalIndependent G x ∧ ∑ v,x v=fractionalNumber G := by
  let K : Set (V → ℝ) := {x | FractionalIndependent G x}
  have eq : K = Icc (fun _ => 0) (fun _ => 1) ∩ ⋂ v, ⋂ w, ⋂ (_ : G.Adj v w), {x : V → ℝ | x v+x w≤1} := by
    ext x
    simp only [K,FractionalIndependent,mem_setOf_eq,mem_inter_iff,Set.mem_Icc,mem_iInter]
    constructor
    · intro h; exact ⟨⟨fun v => (h.1 v).1,fun v => (h.1 v).2⟩,h.2⟩
    · rintro ⟨⟨lo,hi⟩,adj⟩; exact ⟨fun v => ⟨lo v,hi v⟩,adj⟩
  have compact : IsCompact K := by
    rw [eq]
    apply isCompact_Icc.inter_right
    exact isClosed_iInter (fun v => isClosed_iInter (fun w => isClosed_iInter (fun _ =>
      isClosed_le ((continuous_apply v).add (continuous_apply w)) continuous_const)))
  have nonempty : K.Nonempty := ⟨0,fun v => by simp,fun v w _ => by simp⟩
  have cont : Continuous (fun x : V → ℝ => ∑ v,x v) := by fun_prop
  obtain ⟨x,hx,best⟩ := compact.exists_isMaxOn nonempty cont.continuousOn
  refine ⟨x,hx,?_⟩
  symm
  apply csSup_eq_of_forall_le_of_forall_lt_exists_gt
  · exact Nonempty.image _ nonempty
  · rintro _ ⟨y,hy,rfl⟩; exact best hy
  · intro z less; exact ⟨_,⟨x,hx,rfl⟩,less⟩

theorem fractional_sum_le (G : SimpleGraph V) (x : V → ℝ) (h : FractionalIndependent G x) :
    ∑ v,x v≤fractionalNumber G := by
  unfold fractionalNumber
  apply le_csSup (s := (fun y : V → ℝ => ∑ v,y v) '' {y | FractionalIndependent G y}) _ ⟨x,h,rfl⟩
  refine ⟨Fintype.card V,?_⟩
  rintro _ ⟨y,hy,rfl⟩
  simpa using sum_le_sum (s:=univ) (fun v _ => (hy.1 v).2)

/-- A perfect matching pairs off all the constraints, while the constant
one-half weighting attains their sum. -/
theorem fractional_paired (G : SimpleGraph (V×Bool)) (paired : ∀ v,G.Adj (v,false) (v,true)) :
    fractionalNumber G=(Fintype.card V:ℝ) := by
  obtain ⟨x,valid,eq⟩ := fractional_attained G
  apply le_antisymm
  · rw [←eq,Fintype.sum_prod_type]
    simp only [Fintype.sum_bool]
    simpa [add_comm] using sum_le_sum (s:=univ) (fun v _ => valid.2 _ _ (paired v))
  · have h : FractionalIndependent G (fun _ => (1/2:ℝ)) :=
      ⟨fun _ => by norm_num,fun _ _ _ => by norm_num⟩
    have low := fractional_sum_le G _ h
    simpa [Fintype.card_prod] using low

end
end EdgeInducibility
