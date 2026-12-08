import EdgeInducibility.LocalPathUpper
import EdgeInducibility.LocalPathLower
import EdgeInducibility.LocalUnique
import EdgeInducibility.PathSymmetry
import EdgeInducibility.PatternIso

namespace EdgeInducibility.LocalGraph
open SimpleGraph
open scoped Classical
noncomputable section

/-- In Figure 4 the vertical pairs are consecutive vertices of the six-vertex path. -/
def sixPathIso : pathThree.matched ≃g pathGraph 6 := by
  let f (x : Fin 3 × Bool) : Fin 6 := ⟨2*x.1.val+x.2.toNat,by
    have := x.1.isLt
    cases x.2 <;> simp <;> omega⟩
  have bij : Function.Bijective f := by
    constructor
    · rintro ⟨i,a⟩ ⟨j,b⟩ eq
      have h := congrArg Fin.val eq
      change 2*i.val+a.toNat=2*j.val+b.toNat at h
      cases a <;> cases b <;> simp at h ⊢ <;> first | exact Fin.ext (by omega) | omega
    · intro y
      fin_cases y
      · exact ⟨(0,false),rfl⟩
      · exact ⟨(0,true),rfl⟩
      · exact ⟨(1,false),rfl⟩
      · exact ⟨(1,true),rfl⟩
      · exact ⟨(2,false),rfl⟩
      · exact ⟨(2,true),rfl⟩
  refine ⟨Equiv.ofBijective f bij,?_⟩
  rintro ⟨u,i⟩ ⟨v,j⟩
  change (pathGraph 6).Adj (f (u,i)) (f (v,j)) ↔ _
  rw [pathGraph_adj]
  fin_cases u <;> fin_cases v <;> cases i <;> cases j <;> norm_num [f,matched,pathThree,Fin.ext_iff]

theorem pathThree_acyclic : pathThree.Acyclic := by
  apply TopologicalOrder.acyclic (G:=pathThree) ⟨Fin.valEmbedding,fun _=>true,?_⟩
  intro u v i j h e
  change u.val<v.val at h
  fin_cases u <;> fin_cases v <;> cases i <;> cases j <;> norm_num [pathThree,Fin.ext_iff] at *

theorem pathThree_simple : pathThree.SignedSimple := by
  intro x y
  change (if _ then 1 else 0 : ℕ) ≤ 1
  split <;> decide

/-- Theorem 4.13 and the six-vertex path part of Theorem 1.6. -/
theorem theorem4_13 : 5/372 ≤ edgeInducibility (pathGraph 6) ∧ edgeInducibility (pathGraph 6) ≤ 1/36 := by
  have sandwich := theorem4_12 pathThree pathThree_simple (unique_of_acyclic pathThree_acyclic)
  have lower := PathHost.path_inducibility_lower.trans sandwich.1
  have upper := sandwich.2.trans path_inducibility_upper
  rw [aut_iso sixPathIso,path_aut 6 (by decide),edgeInducibility_iso sixPathIso] at lower upper
  norm_num [Fintype.card_fin,Nat.factorial] at lower upper
  constructor <;> linarith
end
end EdgeInducibility.LocalGraph
