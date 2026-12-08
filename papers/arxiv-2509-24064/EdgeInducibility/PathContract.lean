import EdgeInducibility.Plain
import EdgeInducibility.PathSymmetry
import EdgeInducibility.LocalOrder

namespace EdgeInducibility
open Finset SimpleGraph Filter
open scoped Classical Topology
noncomputable section

def pairIndex (t : ℕ) : Fin t×Bool ≃ Fin (2*t) where
  toFun x := ⟨2*x.1.val+x.2.toNat,by
    have h := x.1.isLt
    have b : x.2.toNat≤1 := by cases x.2 <;> decide
    omega⟩
  invFun j := (⟨j.val/2,by have h := j.isLt; omega⟩,decide (j.val%2=1))
  left_inv := by
    rintro ⟨⟨i,hi⟩,b⟩
    cases b <;> simp [Nat.add_div,Nat.add_mod]
  right_inv j := by
    apply Fin.ext
    change 2*(j.val/2)+(decide (j.val%2=1)).toNat=j.val
    by_cases h : j.val%2=1 <;> simp [h] <;> omega

/-- Pair vertices 2i and 2i+1 in the even path. -/
def localPath (t : ℕ) := LocalGraph.contract ((pathGraph (2*t)).comap (pairIndex t))

def evenPathIso (t : ℕ) : (localPath t).matched ≃g pathGraph (2*t) where
  toEquiv := pairIndex t
  map_rel_iff' := by
    intro u v
    have paired (i : Fin t) : ((pathGraph (2*t)).comap (pairIndex t)).Adj (i,false) (i,true) :=
      pathGraph_adj.mpr (Or.inl rfl)
    rw [localPath,LocalGraph.matched_contract _ paired]
    rfl

private theorem localPath_pos {t : ℕ} (u v : Fin t) (i j : Bool) :
    0<(localPath t).mult (u,i) (v,j) ↔
      (u.val+1=v.val ∧ i=true ∧ j=false) ∨ (v.val+1=u.val ∧ i=false ∧ j=true) := by
  simp only [localPath,LocalGraph.contract,comap_adj,pathGraph_adj,pairIndex,Equiv.coe_fn_mk]
  cases i <;> cases j <;> simp [Fin.ext_iff] <;> first | omega | (split_ifs <;> omega)

theorem localPath_forget (t : ℕ) : (localPath t).forget=pathGraph t := by
  ext u v
  rw [pathGraph_adj]
  change (∃i j,0<(localPath t).mult (u,i) (v,j)) ↔ _
  simp only [localPath_pos]
  constructor
  · rintro ⟨i,j,h|h⟩ <;> tauto
  · rintro (h|h)
    · exact ⟨true,false,Or.inl ⟨h,rfl,rfl⟩⟩
    · exact ⟨false,true,Or.inr ⟨h,rfl,rfl⟩⟩

theorem localPath_acyclic (t : ℕ) : (localPath t).Acyclic := by
  apply LocalGraph.TopologicalOrder.acyclic
  refine ⟨⟨Fin.val,Fin.val_injective⟩,fun _=>true,?_⟩
  intro u v i j lt h
  change u.val<v.val at lt
  obtain h|h := (localPath_pos ..).mp h
  · exact h.2.1
  · omega

end
end EdgeInducibility
