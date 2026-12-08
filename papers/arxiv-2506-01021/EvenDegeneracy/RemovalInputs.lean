import EvenDegeneracy.OrderedBlocks
import EvenDegeneracy.UWCounts
import EvenDegeneracy.UWSide

namespace EvenDegeneracy.OrderedBlocks
open Finset UW
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [LinearOrder V]

def B (A : Finset V) := vertices (univ\A) 1 1
def C (A : Finset V) := vertices (univ\A) 1 0

theorem partition_sides (A : Finset V) :
    B A∪C A=univ\A ∧ Disjoint (B A) (C A) ∧
    (B A).card=(Fintype.card V-A.card)/2 ∧
    (C A).card=(Fintype.card V-A.card)/2+(Fintype.card V-A.card)%2 := by
  let W := (univ:Finset V)\A
  have size : W.card=Fintype.card V-A.card := by
    dsimp [W]; rw [card_sdiff_of_subset (subset_univ _),card_univ]
  refine ⟨?_,?_,?_,?_⟩
  · ext v; rw [mem_union,B,C,mem_vertices,mem_vertices]
    constructor
    · rintro (⟨hv,_⟩|⟨hv,_⟩) <;> exact hv
    · intro hv
      have le := label_bound W 1 ⟨v,hv⟩
      by_cases eq : label W 1 ⟨v,hv⟩=1
      · exact Or.inl ⟨hv,eq⟩
      · exact Or.inr ⟨hv,by change label W 1 ⟨v,hv⟩=0; omega⟩
  · apply disjoint_left.mpr
    intro v hb hc
    obtain ⟨hv,h⟩ := (mem_vertices ..).mp hb
    obtain ⟨_,g⟩ := (mem_vertices ..).mp hc
    exact Nat.one_ne_zero (h.symm.trans g)
  · have c := vertex_card W 1 (1 : Fin 2)
    have small := Nat.mod_lt W.card (by decide : 0<2)
    change (vertices W 1 1).card=W.card/2+(if 1<W.card%2 then 1 else 0) at c
    simp only [if_neg (show ¬1<W.card%2 by omega),add_zero] at c
    exact c.trans (congrArg (·/2) size)
  · have c := vertex_card W 1 (0 : Fin 2)
    have small := Nat.mod_lt W.card (by decide : 0<2)
    change (vertices W 1 0).card=_
    change (vertices W 1 0).card=W.card/2+(if 0<W.card%2 then 1 else 0) at c
    rw [←size,c]
    split <;> omega

structure Plan (V : Type*) [LinearOrder V] where
  A : Finset V
  U : Finset V
  W : Finset V
  au : Disjoint A U
  aw : Disjoint A W
  uw : Disjoint U W

def plans (A : Finset V) : Plan V × Plan V := by
  have uni := (partition_sides A).1
  have disj := (partition_sides A).2.1
  have ab : Disjoint A (B A) := disjoint_left.mpr fun v ha hb=>
    (mem_sdiff.mp (uni ▸ mem_union_left (C A) hb)).2 ha
  have ac : Disjoint A (C A) := disjoint_left.mpr fun v ha hc=>
    (mem_sdiff.mp (uni ▸ mem_union_right (B A) hc)).2 ha
  exact (⟨A,B A,C A,ab,ac,disj⟩,⟨A,C A,B A,ac,ab,disj.symm⟩)

namespace Plan
variable (D : Plan V)

def blocks (s : ℕ) (i : Fin s) := vertices D.W s (i.val+1)
def reserve (s : ℕ) := vertices D.W s 0
def targets := D.A.sort (·≤·) ++ D.U.sort (·≤·)
def ambientLabel (s : ℕ) (v : V) := if h : v∈D.W then label D.W s ⟨v,h⟩ else 0

omit [Fintype V] in
theorem target_nd : D.targets.Nodup := by
  apply List.nodup_append.mpr
  refine ⟨D.A.sort_nodup _,D.U.sort_nodup _,?_⟩
  intro x hx y hy eq
  subst y; exact disjoint_left.mp D.au (by simpa using hx) (by simpa using hy)

omit [Fintype V] in
theorem target_out {v : V} (hv : v∈D.targets) : v∉D.W := by
  rcases List.mem_append.mp hv with h|h
  · exact disjoint_left.mp D.aw (by simpa using h)
  · exact disjoint_left.mp D.uw (by simpa using h)

omit [Fintype V] in
theorem partition (s : ℕ) (j : Fin s) (v : V) :
    v∈D.blocks s j ↔ v∈D.W ∧ D.ambientLabel s v=j.val+1 := by
  rw [blocks,mem_vertices]; by_cases h : v∈D.W <;> simp [ambientLabel,h]

/-- Both orders and both full partitions are chosen before sampling the graph. -/
def makePrefix (s : ℕ) (hs : 0<s) (G : SimpleGraph V) (p : ℕ)
    (ok : Succeeds (trace G (D.blocks s) hs univ 0 (D.targets.take p))) : Prefix V s where
  G := G
  W := D.W
  reserve := D.reserve s
  label := D.ambientLabel s
  reserve_sub := fun v hv=>((mem_vertices ..).mp hv).choose
  label_zero := fun v hv=>by
    obtain ⟨h,eq⟩ := (mem_vertices ..).mp hv
    simpa [ambientLabel,h] using eq
  B := D.blocks s
  partition := D.partition s
  hs := hs
  targets := D.targets.take p
  nd := D.target_nd.take
  outside := fun _ hv=>D.target_out (List.mem_of_mem_take hv)
  success := ok

def sideRun (s : ℕ) (hs : 0<s) (G : SimpleGraph V)
    (ok : Succeeds (trace G (D.blocks s) hs univ 0 D.targets)) : SideRun V s where
  G := G
  W := D.W
  started := univ
  includes := subset_univ _
  B := D.blocks s
  hs := hs
  block := label D.W s
  bound := label_bound D.W s
  reverse := label_reverse D.W s
  contained := fun _ _ hv=>((mem_vertices ..).mp hv).choose
  partition := fun _ v=>by simp [blocks,mem_vertices,v.property]
  targets := D.targets
  nd := D.target_nd
  active := by simp
  outside := fun _ hv=>D.target_out hv
  ok := ok

theorem current_lower (s : ℕ) (hs : 0<s) (G : SimpleGraph V) (p : ℕ)
    (ok : Succeeds (trace G (D.blocks s) hs univ 0 (D.targets.take p))) :
    let F := D.makePrefix s hs G p ok
    D.W.card/(s+1)-F.order.length/s≤(F.candidateBlock F.order.length).card := by
  let F := D.makePrefix s hs G p ok
  change _≤(F.candidateBlock F.order.length).card
  rw [F.current_card]
  apply Nat.sub_le_sub_right
  change D.W.card/(s+1)≤(vertices D.W s (F.order.length%s+1)).card
  have h := vertex_card D.W s ⟨F.order.length%s+1,by have := Nat.mod_lt F.order.length hs; omega⟩
  exact (Nat.le_add_right ..).trans_eq h.symm

end Plan
end
end EvenDegeneracy.OrderedBlocks
