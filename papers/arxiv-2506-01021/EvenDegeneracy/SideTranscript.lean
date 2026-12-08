import EvenDegeneracy.SortedQueries
import EvenDegeneracy.UWPairedAtom

namespace EvenDegeneracy.OrderedBlocks.Plan
open Finset Random UW
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [LinearOrder V] {s : ℕ}

def experiment (D : Plan V) (hs : 0<s) : Experiment V s := ⟨D.blocks s,hs,D.targets⟩

private theorem inside_iff {B C : Finset V} (disj : Disjoint B C) (v : B) (S : Finset V) (x y : Pair V→Bit)
    (raw : outside (Stars.interior B C) x=outside (Stars.interior B C) y) :
    Stars.parity x (star v.val S)=Stars.parity y (star v.val S) ↔
      Stars.parity x (star v.val S∩Stars.internal B)=Stars.parity y (star v.val S∩Stars.internal B) := by
  rw [UW.star_inside _ v.property,←UW.parity_local B S v,←UW.parity_local B S v]
  exact UW.parity_side_iff disj v S x y raw

private theorem principal_mem (D : Plan V) (hs : 0<s) (G : SimpleGraph V)
    (ok : Succeeds ((D.experiment hs).run G)) {r : Round V} (h : r∈(D.experiment hs).run G) :
    r.pivot∈D.A ∨ r.pivot∈D.U := by
  have eq := (D.fullPrefix hs G ok).all_pivots
  change ((D.experiment hs).run G).map Round.pivot = D.targets at eq
  have mem : r.pivot ∈ D.targets := eq ▸ List.mem_map.mpr ⟨r,h,rfl⟩
  simpa [targets] using mem

private theorem Astar (D : Plan V) {a : V} (ha : a∈D.A) (S : Finset V) (x y : Pair V→Bit)
    (out : outside (Stars.interior D.U D.W) x=outside (Stars.interior D.U D.W) y) :
    Stars.parity x (star a S)=Stars.parity y (star a S) := by
  apply sum_congr rfl
  intro e he
  have off (T : Finset V) (no : a∉T) : e∉Stars.internal T := by
    rw [internal_eq_within]; exact disjoint_left.mp (star_internal_disjoint no) he
  exact congrFun out ⟨e,fun h=>(mem_union.mp h).elim
    (off _ (disjoint_left.mp D.au ha)) (off _ (disjoint_left.mp D.aw ha))⟩

private theorem earlier (D : Plan V) (hs : 0<s) (G : SimpleGraph V) (ok : Succeeds ((D.experiment hs).run G))
    (x y : Pair V→Bit) (out : outside (Stars.interior D.U D.W) x=outside (Stars.interior D.U D.W) y)
    (pre : List (Round V)) (r : Round V) (post : List (Round V))
    (split : (D.experiment hs).run G=pre++r::post) (hu : r.pivot∈D.U) :
    Stars.parity x (star r.pivot r.remaining)=Stars.parity y (star r.pivot r.remaining) ↔
      Stars.Side.principalQueries (Stars.sideBits D.U x) ⟨r.pivot,hu⟩=
        Stars.Side.principalQueries (Stars.sideBits D.U y) ⟨r.pivot,hu⟩ := by
  exact (inside_iff D.uw ⟨r.pivot,hu⟩ r.remaining x y out).trans
    (by rw [D.principal_parity hs G ok pre r post split hu x,D.principal_parity hs G ok pre r post split hu y])

private theorem auxiliary (D : Plan V) (hs : 0<s) (G : SimpleGraph V) (ok : Succeeds ((D.experiment hs).run G))
    (x y : Pair V→Bit) (out : outside (Stars.interior D.U D.W) x=outside (Stars.interior D.U D.W) y)
    (pre : List (Round V)) (r : Round V) (post : List (Round V))
    (split : (D.experiment hs).run G=pre++r::post) (v : D.W)
    (j : Fin (D.sideRun s hs G ok).order.length) (hj : r.used=j.val) :
    Stars.parity x (star v.val r.remaining)=Stars.parity y (star v.val r.remaining) ↔
      Stars.parity (Stars.sideBits D.W x) ((D.sideRun s hs G ok).side.qRow j v)=
        Stars.parity (Stars.sideBits D.W y) ((D.sideRun s hs G ok).side.qRow j v) := by
  let L := D.sideRun s hs G ok
  have ex := auxiliary_row L x pre r post split v j hj
  have ey := auxiliary_row L y pre r post split v j hj
  have swap : outside (Stars.interior D.W D.U) x=outside (Stars.interior D.W D.U) y := by
    funext e
    exact congrFun out ⟨e.val,fun h=>e.property (mem_union.mp h |>.elim (mem_union_right _) (mem_union_left _))⟩
  have same := inside_iff D.uw.symm v r.remaining x y swap
  exact same.trans ((congrArg₂ Eq ex ey).to_iff)

private theorem visit_at (D : Plan V) (hs : 0<s) (G : SimpleGraph V) (ok : Succeeds ((D.experiment hs).run G))
    (r : Round V) (hr : r∈(D.experiment hs).run G) (w : V) (hw : w∈r.tested) :
    let L := D.sideRun s hs G ok
    ∃ (v : D.W) (j : Fin L.order.length),v.val=w ∧ L.side.queried j v ∧ r.used=j.val := by
  let F := D.fullPrefix hs G ok
  let L := D.sideRun s hs G ok
  obtain ⟨k,center,_⟩ := F.queried_helper false r hr hw
  have hW : w∈D.W := center ▸ k.property.1
  let v : D.W := ⟨w,hW⟩
  obtain ⟨pre,post,split⟩ := List.append_of_mem hr
  obtain ⟨_,_,err⟩ := round_at G _ hs univ 0 _ pre r post split
  cases h : r.move with
  | failed => exact (ok r hr h).elim
  | alone =>
    have ev := (round_alone_iff G _ hs _ _ _).mp ((congrArg Round.move err).symm.trans h)
    have emp := congrArg Round.tested err
    rw [round_tested,if_pos ev] at emp
    exact (notMem_empty _ (emp ▸ hw)).elim
  | pair a =>
    obtain ⟨i,e,_⟩ := F.visited_of_pair r hr h
    obtain ⟨_,_,_,_,hused⟩ := F.visited_spec i
    have t : r.used=i.val := e ▸ hused
    obtain ⟨alive,used,tested,_⟩ := prefix_state G _ hs univ 0 _ pre r post split
    rw [tested (by simp [h]),mem_inter] at hw
    have block : L.side.block v=i.val%s+1 :=
      (L.partition ⟨i.val%s,Nat.mod_lt _ hs⟩ v).mp (t ▸ hw.1)
    exact ⟨v,i,rfl,⟨block,t ▸ (L.remaining_iff pre r post split v).mp hw.2⟩,t⟩

theorem exposed_exterior (D : Plan V) (hs : 0<s) (G : SimpleGraph V) (ok : Succeeds ((D.experiment hs).run G)) :
    Disjoint (exposed ((D.experiment hs).run G)) (Stars.interior D.U D.W) := by
  apply disjoint_left.mpr
  intro e he hin
  obtain ⟨S,hS,mem⟩ := mem_biUnion.mp he
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hS)
  obtain ⟨w,hw,eq⟩ := (mem_star ..).mp mem
  obtain ⟨v,_,rfl,_,_⟩ := D.visit_at hs G ok r hr w hw
  have offU : v.val∉D.U := fun h=>disjoint_left.mp D.uw h v.property
  have offW : r.pivot∉D.W := (D.principal_mem hs G ok hr).elim (fun h=>disjoint_left.mp D.aw h) (fun h=>disjoint_left.mp D.uw h)
  simp [Stars.interior,internal_eq_within,potentialWithin,pair_between_iff e eq,offU,offW] at hin

private theorem query_iff (tr : List (Round V)) (x y : Pair V→Bit) :
    (∀S∈parityQueries tr,Stars.parity x S=Stars.parity y S) ↔
    (∀r∈tr,Stars.parity x (star r.pivot r.remaining)=Stars.parity y (star r.pivot r.remaining)) ∧
      ∀r∈tr,∀w∈r.tested,Stars.parity x (star w r.remaining)=Stars.parity y (star w r.remaining) := by
  simp [parityQueries,pivotRows,helperRows,or_imp,forall_and]
  intro _
  exact ⟨fun h r hr w hw=>h _ r hr w hw rfl,fun h _ r hr w hw eq=>eq ▸ h r hr w hw⟩

/-- The full parity observations of one run are exactly its principal and auxiliary
side parities once the exterior of both sides has been revealed. -/
theorem row_agreement_iff (D : Plan V) (hs : 0<s) (G : SimpleGraph V)
    (ok : Succeeds ((D.experiment hs).run G)) (x y : Pair V→Bit)
    (out : outside (Stars.interior D.U D.W) x=outside (Stars.interior D.U D.W) y) :
    (∀S∈parityQueries ((D.experiment hs).run G),Stars.parity x S=Stars.parity y S) ↔
    Stars.Side.principalQueries (Stars.sideBits D.U x)=Stars.Side.principalQueries (Stars.sideBits D.U y) ∧
    (D.sideRun s hs G ok).side.auxiliaryQueries (Stars.sideBits D.W x)=
      (D.sideRun s hs G ok).side.auxiliaryQueries (Stars.sideBits D.W y) := by
  let F := D.fullPrefix hs G ok
  let L := D.sideRun s hs G ok
  rw [query_iff]
  constructor
  · rintro ⟨pivot,aux⟩
    constructor
    · funext v
      have mem : v.val∈F.targets := List.mem_append_right _ (by simp : v.val∈D.U.sort (·≤·))
      rw [←F.all_pivots] at mem
      obtain ⟨r,hr,eq⟩ := List.mem_map.mp mem
      obtain ⟨pre,post,split⟩ := List.append_of_mem hr
      have hu : r.pivot∈D.U := eq.symm ▸ v.property
      have val := (D.earlier hs G ok x y out pre r post split hu).mp (pivot _ hr)
      exact (show (⟨r.pivot,hu⟩:D.U)=v from Subtype.ext eq) ▸ val
    · funext v j
      obtain ⟨pre,r,post,split,_,used,tested⟩ := L.queries_at j.val
      have hr : r∈L.transcript := by rw [split]; simp
      exact (D.auxiliary hs G ok x y out pre r post split v j.val used).mp
        (aux r hr _ ((tested v).mpr (mem_filter.mp j.property).2))
  · rintro ⟨pe,qe⟩
    constructor
    · intro r hr
      obtain ⟨pre,post,split⟩ := List.append_of_mem hr
      rcases D.principal_mem hs G ok hr with ha|hu
      · exact D.Astar ha _ _ _ out
      · exact (D.earlier hs G ok x y out pre r post split hu).mpr (congrFun pe _)
    · intro r hr w hw
      obtain ⟨v,j,rfl,visit,used⟩ := D.visit_at hs G ok r hr w hw
      obtain ⟨pre,post,split⟩ := List.append_of_mem hr
      exact (D.auxiliary hs G ok x y out pre r post split v j used).mpr
        (congrFun (congrFun qe v) ⟨j,mem_filter.mpr ⟨mem_univ _,visit⟩⟩)

end
end EvenDegeneracy.OrderedBlocks.Plan
