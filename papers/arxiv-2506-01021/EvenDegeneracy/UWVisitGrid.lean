import EvenDegeneracy.UWAuxiliary
import EvenDegeneracy.UWRestrict

namespace EvenDegeneracy.UW
open Finset Random
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [LinearOrder V] {s : ℕ}

structure Prefix (V : Type*) [Fintype V] [LinearOrder V] (s : ℕ) where
  G : SimpleGraph V
  W : Finset V
  reserve : Finset V
  label : V→ℕ
  reserve_sub : reserve⊆W
  label_zero : ∀v∈reserve,label v=0
  B : Fin s→Finset V
  partition : ∀j v,v∈B j ↔ v∈W ∧ label v=j.val+1
  hs : 0<s
  targets : List V
  nd : targets.Nodup
  outside : ∀v∈targets,v∉W
  success : Succeeds (trace G B hs univ 0 targets)

namespace Prefix
variable (F : Prefix V s)

def tr := trace F.G F.B F.hs univ 0 F.targets
def order := helpers F.tr
def left := (univ : Finset V) \ (removed F.tr).toFinset

theorem order_nodup : F.order.Nodup :=
  helpers_nodup F.G F.B F.hs univ 0 F.targets F.nd (by simp)
    (fun v hv j h=>F.outside v hv ((F.partition j v).mp h).1) F.success

theorem cyclic (j : Fin F.order.length) :
    F.order.get j∈F.W ∧ F.label (F.order.get j)=j.val%s+1 := by
  apply (F.partition ⟨j.val%s,Nat.mod_lt _ F.hs⟩ _).mp
  simpa [order,tr,blockAt] using auxiliary_block F.G F.B F.hs univ 0 F.targets F.tr rfl j

/-- Add one prospective visit for the odd branch when extracting the estimates before a round. -/
def grid (extra : Bool) : Grid V s F.order.length (F.order.length+extra.toNat) where
  W := F.W
  reserve := F.reserve
  reserve_sub := F.reserve_sub
  block := F.label
  reserved := F.label_zero
  order := ⟨F.order.get,List.nodup_iff_injective_get.mp F.order_nodup⟩
  inside := fun i=>(F.cyclic i).1
  cycle := fun i=>(F.cyclic i).2
  hs := F.hs
  visits_le := by cases extra <;> simp

private theorem time_iff (extra : Bool) (v : V) (i : ℕ) (hi : i≤F.order.length) :
    i≤(F.grid extra).time v ↔ v∉F.order.take i := by
  rw [List.mem_take_iff_getElem]
  by_cases has : ∃ j : Fin F.order.length,F.order.get j=v
  · obtain ⟨j,rfl⟩ := has
    change i≤(F.grid extra).time ((F.grid extra).order j) ↔ _
    rw [Grid.time_order]
    constructor
    · rintro le ⟨k,hk,eq⟩
      have same : (⟨k,(lt_min_iff.mp hk).2⟩ : Fin F.order.length)=j :=
        List.nodup_iff_injective_get.mp F.order_nodup eq
      have ek : k=j.val := congrArg Fin.val same
      have := (lt_min_iff.mp hk).1
      omega
    · intro off; by_contra! small
      exact off ⟨j.val,lt_min small j.isLt,rfl⟩
  · have no : ¬∃j,(F.grid extra).order j=v := has
    simp only [Grid.time,dif_neg no,hi,true_iff]
    rintro ⟨k,hk,eq⟩
    exact has ⟨⟨k,(lt_min_iff.mp hk).2⟩,eq⟩

theorem live_eq (extra : Bool) (pre : List (Round V)) (r : Round V) (post : List (Round V))
    (split : F.tr=pre++r::post) : r.remaining∩F.W=(F.grid extra).alive r.used := by
  obtain ⟨live,used,_,_⟩ := prefix_state F.G F.B F.hs univ 0 F.targets pre r post split
  have len : r.used≤F.order.length := by simp [order,used,split,helpers]
  have pref : F.order.take r.used=helpers pre := by simp [order,used,split,helpers]
  ext v
  simp only [Grid.alive,mem_filter,mem_inter]
  change _ ↔ v∈F.W ∧ _
  rw [F.time_iff extra v r.used len,pref,live]
  simp only [mem_sdiff,mem_univ,true_and,mem_union,List.mem_toFinset]
  constructor
  · rintro ⟨neg,mem⟩; exact ⟨mem,fun h=>neg (.inr h)⟩
  · rintro ⟨mem,neg⟩
    exact ⟨fun h=>h.elim (fun hv=>F.outside _ (List.mem_of_mem_take hv) mem) neg,mem⟩

theorem all_pivots : F.tr.map Round.pivot=F.targets := by
  let G := F.G
  let B := F.B
  let hs := F.hs
  suffices ∀(xs : List V) (S : Finset V) q, Succeeds (trace G B hs S q xs) →
      (trace G B hs S q xs).map Round.pivot=xs from this _ _ _ F.success
  intro xs
  induction xs with
  | nil => simp [trace]
  | cons u us ih =>
    intro S q ok
    rw [trace] at ok ⊢
    cases h : (round G B hs S q u).move with
    | failed => exact (ok _ List.mem_cons_self h).elim
    | alone | pair =>
      simp only [h] at ok
      simp only [List.map_cons,round_pivot,List.cons.injEq,true_and]
      exact ih _ _ (fun r hr=>ok r (List.mem_cons_of_mem _ hr))

theorem left_eq (extra : Bool) : F.left ∩ F.W=(F.grid extra).alive F.order.length := by
  ext v
  simp only [left,removed_eq F.tr F.success,F.all_pivots,Grid.alive,mem_filter,mem_inter,
    mem_sdiff,mem_univ,true_and,mem_union,List.mem_toFinset]
  change _ ↔ v∈F.W ∧ _
  rw [F.time_iff extra v _ le_rfl,List.take_length]
  exact ⟨fun ⟨off,h⟩=>⟨h,fun hv=>off (.inr hv)⟩,
    fun ⟨h,off⟩=>⟨fun hv=>hv.elim (fun u=>F.outside _ u h) off,h⟩⟩

private theorem lookup_helper (i : Fin F.order.length) :
    ∃ r, ∃ pre post,F.tr=pre++r::post ∧ r.move=.pair (F.order.get i) ∧ r.used=i.val := by
  obtain ⟨pre,r,post,h,mv,eq⟩ := split_helper F.tr i.val i.isLt
  exact ⟨r,pre,post,h,mv,by simpa [eq] using (prefix_state F.G F.B F.hs univ 0 F.targets pre r post h).2.1⟩

def visitedRound (i : Fin F.order.length) := (F.lookup_helper i).choose

theorem visited_spec (i : Fin F.order.length) :
    ∃ pre post,F.tr=pre++F.visitedRound i::post ∧ (F.visitedRound i).move=.pair (F.order.get i) ∧
      (F.visitedRound i).used=i.val := (F.lookup_helper i).choose_spec

def liveRow (j : ℕ) : Finset V := if h : j<F.order.length then (F.visitedRound ⟨j,h⟩).remaining else F.left

theorem liveRow_eq (extra : Bool) (k : (F.grid extra).Key) :
    F.liveRow ((F.grid extra).start k) ∩ F.W=(F.grid extra).alive ((F.grid extra).start k) := by
  let j := (F.grid extra).start k
  by_cases lt : j<F.order.length
  · obtain ⟨pre,post,split,_,t⟩ := F.visited_spec ⟨j,lt⟩
    change F.liveRow j∩F.W=(F.grid extra).alive j
    rw [liveRow,dif_pos lt, F.live_eq extra _ _ _ split,t]
  · have eq : j=F.order.length := by
      have := k.val.1.isLt
      change k.val.1.val=F.order.length
      change ¬k.val.1.val<F.order.length at lt
      have hb : extra.toNat≤1 := by cases extra <;> decide
      omega
    change F.liveRow j ∩ F.W=(F.grid extra).alive j
    rw [eq]; simpa [liveRow] using F.left_eq extra

end Prefix
end
end EvenDegeneracy.UW
