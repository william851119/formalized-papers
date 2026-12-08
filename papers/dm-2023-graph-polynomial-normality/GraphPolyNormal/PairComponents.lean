import GraphPolyNormal.Components

namespace GraphPolyNormal.Indep
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {S : Finset V}

def outside (G : SimpleGraph V) (S H : Finset V) :=
  S.filter (fun x=>x∉H ∧ ∀v∈H,¬G.Adj v x)

@[simp] theorem mem_outside {H : Finset V} {x : V} :
    x∈outside G S H ↔ x∈S ∧ x∉H ∧ ∀v∈H,¬G.Adj v x := mem_filter

abbrev Pair (V : Type*) := Finset V × Finset V

/-- The oriented bipartitions of connected induced subgraphs rooted in S. -/
def shores (G : SimpleGraph V) (S : Finset V) : Finset (Pair V) :=
  (independentSets G S ×ˢ independentSets G S).filter (fun p=>Disjoint p.1 p.2 ∧ ConnectedSet G (p.1∪p.2))

@[simp] theorem mem_shores {u : Pair V} : u∈shores G S ↔
    (u.1∈independentSets G S ∧ u.2∈independentSets G S) ∧ Disjoint u.1 u.2 ∧ ConnectedSet G (u.1∪u.2) := by
  simp only [shores,mem_filter,mem_product]

def Present (G : SimpleGraph V) (S : Finset V) (u a : Pair V) :=
  u.1⊆a.1 ∧ u.2⊆a.2 ∧ a.1\u.1⊆outside G S (u.1∪u.2) ∧ a.2\u.2⊆outside G S (u.1∪u.2)

theorem swap_shores {u : Pair V} : u.swap∈shores G S ↔ u∈shores G S := by
  simp only [mem_shores,Prod.fst_swap,Prod.snd_swap,union_comm u.2 u.1,disjoint_comm (a:=u.2)]
  tauto

theorem swap_present {u a : Pair V} : Present G S u.swap a.swap ↔ Present G S u a := by
  simp only [Present,Prod.fst_swap,Prod.snd_swap,union_comm u.2 u.1]; tauto

private def diff (a : Pair V) := (a.1\a.2)∪(a.2\a.1)

private theorem present_data {u a : Pair V} (sh : u∈shores G S) (pr : Present G S u a) :
    Component G (u.1∪u.2) (diff a) ∧ u.1=a.1∩(u.1∪u.2) ∧ u.2=a.2∩(u.1∪u.2) := by
  obtain ⟨_,dis,conn⟩ := mem_shores.mp sh
  obtain ⟨left,right,lout,rout⟩ := pr
  let H := u.1∪u.2
  have l {x} (xa : x∈a.1) (xh : x∈H) : x∈u.1 := by
    by_contra no
    exact (mem_outside.mp (lout (mem_sdiff.mpr ⟨xa,no⟩))).2.1 xh
  have r {x} (xb : x∈a.2) (xh : x∈H) : x∈u.2 := by
    by_contra no
    exact (mem_outside.mp (rout (mem_sdiff.mpr ⟨xb,no⟩))).2.1 xh
  refine ⟨⟨?_,conn,?_⟩,Subset.antisymm (subset_inter left subset_union_left) (fun x hx=>l (mem_inter.mp hx).1 (mem_inter.mp hx).2),
    Subset.antisymm (subset_inter right subset_union_right) (fun x hx=>r (mem_inter.mp hx).1 (mem_inter.mp hx).2)⟩
  · intro x hx
    rcases mem_union.mp hx with hl|hr
    · exact mem_union_left _ (mem_sdiff.mpr ⟨left hl,fun other=>disjoint_left.mp dis hl (r other hx)⟩)
    · exact mem_union_right _ (mem_sdiff.mpr ⟨right hr,fun other=>disjoint_left.mp dis (l other hx) hr⟩)
  · intro x hx y hy edge
    by_contra off
    rcases mem_union.mp hy with ab|ba
    · exact (mem_outside.mp (lout (mem_sdiff.mpr ⟨(mem_sdiff.mp ab).1,fun h=>off (mem_union_left _ h)⟩))).2.2 x hx edge
    · exact (mem_outside.mp (rout (mem_sdiff.mpr ⟨(mem_sdiff.mp ba).1,fun h=>off (mem_union_right _ h)⟩))).2.2 x hx edge

private theorem oriented {a : Pair V} (left : a.1∈independentSets G S) (right : a.2∈independentSets G S)
    {H : Finset V} (component : Component G H (diff a)) :
    let u : Pair V := (a.1∩H,a.2∩H)
    u∈shores G S ∧ Present G S u a := by
  intro u
  obtain ⟨asub,ai⟩ := mem_independentSets.mp left
  obtain ⟨bsub,bi⟩ := mem_independentSets.mp right
  have cover : u.1∪u.2=H := by
    ext x
    simp only [u,mem_union,mem_inter]
    constructor
    · tauto
    · intro h
      rcases mem_union.mp (component.1 h) with ab|ba
      · exact Or.inl ⟨(mem_sdiff.mp ab).1,h⟩
      · exact Or.inr ⟨(mem_sdiff.mp ba).1,h⟩
  have sep : Disjoint u.1 u.2 := by
    apply Finset.disjoint_left.mpr
    intro x ax bx
    rcases mem_union.mp (component.1 (mem_inter.mp ax).2) with ab|ba
    · exact (mem_sdiff.mp ab).2 (mem_inter.mp bx).1
    · exact (mem_sdiff.mp ba).2 (mem_inter.mp ax).1
  have out {x} (xh : x∉H) (xs : x∈a.1 ∨ x∈a.2) : x∈outside G S H := by
    refine mem_outside.mpr ⟨xs.elim (fun h=>asub h) (fun h=>bsub h),xh,?_⟩
    intro v hv edge
    by_cases xd : x∈diff a
    · exact xh (component.2.2 v hv x xd edge)
    have both : x∈a.1 ∧ x∈a.2 := by
      simp only [diff,mem_union,mem_sdiff] at xd
      tauto
    rcases mem_union.mp (component.1 hv) with ab|ba
    · exact ai (mem_sdiff.mp ab).1 both.1 edge.ne edge
    · exact bi (mem_sdiff.mp ba).1 both.2 edge.ne edge
  refine ⟨mem_shores.mpr ⟨⟨mem_independentSets.mpr ⟨inter_subset_left.trans asub,ai.mono inter_subset_left⟩,
    mem_independentSets.mpr ⟨inter_subset_left.trans bsub,bi.mono inter_subset_left⟩⟩,sep,cover ▸ component.2.1⟩,
    inter_subset_left,inter_subset_left,?_,?_⟩
  · intro x hx
    rw [cover]
    exact out (fun h=>(mem_sdiff.mp hx).2 (mem_inter.mpr ⟨(mem_sdiff.mp hx).1,h⟩)) (Or.inl (mem_sdiff.mp hx).1)
  · intro x hx
    rw [cover]
    exact out (fun h=>(mem_sdiff.mp hx).2 (mem_inter.mpr ⟨(mem_sdiff.mp hx).1,h⟩)) (Or.inr (mem_sdiff.mp hx).1)

def active (G : SimpleGraph V) (S : Finset V) (a : Pair V) := (shores G S).filter (fun u=>Present G S u a)

/-- The first shores partition the vertices of the first independent set
which do not belong to the second. -/
theorem total_left {a : Pair V} (left : a.1∈independentSets G S) (right : a.2∈independentSets G S) :
    (∑u∈active G S a,u.1.card)=(a.1\a.2).card := by
  have cover : (active G S a).biUnion Prod.fst=a.1\a.2 := by
    ext x
    constructor
    · intro mem
      obtain ⟨u,h,xu⟩ := mem_biUnion.mp mem
      have ⟨sh,pr⟩ := mem_filter.mp h
      have dat := present_data sh pr
      have m := dat.1.1 (mem_union_left u.2 xu)
      rcases mem_union.mp m with ab|ba
      · exact ab
      · exact ((mem_sdiff.mp ba).2 (pr.1 xu)).elim
    · intro mem
      obtain ⟨H,c,xH⟩ := component_exists G (diff a) (mem_union_left _ mem)
      exact mem_biUnion.mpr ⟨_,mem_filter.mpr (oriented left right c),mem_inter.mpr ⟨(mem_sdiff.mp mem).1,xH⟩⟩
  rw [←cover,card_biUnion]
  intro u um v vm ne
  apply Finset.disjoint_left.mpr
  intro x xu xv
  have U := present_data (mem_filter.mp um).1 (mem_filter.mp um).2
  have W := present_data (mem_filter.mp vm).1 (mem_filter.mp vm).2
  have eq := component_unique G U.1 W.1 (mem_union_left u.2 xu) (mem_union_left v.2 xv)
  exact ne (Prod.ext (U.2.1.trans ((congrArg (a.1∩·) eq).trans W.2.1.symm))
    (U.2.2.trans ((congrArg (a.2∩·) eq).trans W.2.2.symm)))

end
end GraphPolyNormal.Indep
