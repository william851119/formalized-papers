import EvenDegeneracy.UWAuxiliary
import EvenDegeneracy.Stars.Side

namespace EvenDegeneracy.UW
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} [LinearOrder V] {s : ℕ}

structure SideRun (V : Type*) [LinearOrder V] (s : ℕ) where
  G : SimpleGraph V
  W : Finset V
  started : Finset V
  includes : W ⊆ started
  B : Fin s → Finset V
  hs : 0<s
  block : W → ℕ
  bound : ∀v,block v ≤ s
  reverse : Antitone block
  contained : ∀j,B j ⊆ W
  partition : ∀j (v:W),v.val∈B j ↔ block v=j.val+1
  targets : List V
  nd : targets.Nodup
  active : ∀v∈targets,v∈started
  outside : ∀v∈targets,v∉W
  ok : Succeeds (trace G B hs started 0 targets)

namespace SideRun
variable (D : SideRun V s)

def transcript := trace D.G D.B D.hs D.started 0 D.targets
def order := helpers D.transcript

private theorem ndOrder : D.order.Nodup :=
  helpers_nodup D.G D.B D.hs D.started 0 D.targets D.nd D.active
    (fun v hv j h=>D.outside v hv (D.contained j h)) D.ok

private theorem inBlock (j : Fin D.order.length) : D.order.get j∈D.B ⟨j.val%s,Nat.mod_lt _ D.hs⟩ := by
  simpa [order,transcript,blockAt] using auxiliary_block D.G D.B D.hs D.started 0 D.targets D.transcript rfl j

def side : Stars.Side D.W s D.order.length where
  block := D.block
  bound := D.bound
  reverse := D.reverse
  removed := ⟨fun j=>⟨D.order.get j,D.contained _ (D.inBlock j)⟩,
    fun _ _ e=>List.nodup_iff_injective_get.mp D.ndOrder (congrArg Subtype.val e)⟩
  cyclic := fun i=>(D.partition ⟨i.val%s,Nat.mod_lt _ D.hs⟩
    ⟨D.order.get i,D.contained _ (D.inBlock i)⟩).mp (D.inBlock i)

/-- The live W vertices in any round are exactly those whose auxiliary indices have not passed. -/
theorem remaining_iff (pre : List (Round V)) (r : Round V) (post : List (Round V))
    (split : D.transcript = pre ++ r::post) (v : D.W) :
    v.val∈r.remaining ↔ v∈D.side.remaining r.used := by
  obtain ⟨live,used,_,_⟩ := prefix_state D.G D.B D.hs D.started 0 D.targets pre r post split
  have off : v.val ∉ (D.targets.take pre.length).toFinset :=
    fun hv=>D.outside _ (List.mem_of_mem_take (List.mem_toFinset.mp hv)) v.property
  have pref : D.order.take r.used=helpers pre := by
    simp [order,split,helpers,used]
  rw [live,Finset.mem_sdiff,Finset.mem_union,Stars.Side.mem_remaining]
  simp only [D.includes v.property,true_and,off,false_or,List.mem_toFinset]
  rw [←pref,List.mem_take_iff_getElem]
  constructor
  · intro h i hi eq
    apply h
    exact ⟨i.val,lt_min hi i.isLt,congrArg Subtype.val eq⟩
  · rintro h ⟨i,hi,eq⟩
    exact h ⟨i,(lt_min_iff.mp hi).2⟩ (lt_min_iff.mp hi).1 (Subtype.ext eq)

/-- The queried helper centers in the round selecting helper j are exactly Side.queried j. -/
theorem queries_at (j : Fin D.order.length) :
    ∃ pre r post, D.transcript=pre++r::post ∧ r.move=.pair (D.order.get j) ∧ r.used=j.val ∧
      ∀v:D.W,v.val∈r.tested ↔ D.side.queried j v := by
  obtain ⟨pre,r,post,split,mv,hlen⟩ := split_helper D.transcript j.val j.isLt
  obtain ⟨_,used,tested,_⟩ := prefix_state D.G D.B D.hs D.started 0 D.targets pre r post split
  have t : r.used=j.val := by simpa [hlen] using used
  refine ⟨pre,r,post,split,mv,t,?_⟩
  intro v
  rw [tested (by simp [mv]),mem_inter,D.remaining_iff pre r post split,t]
  exact and_congr (D.partition ⟨j.val%s,Nat.mod_lt _ D.hs⟩ v) Iff.rfl

end SideRun
end
end EvenDegeneracy.UW
