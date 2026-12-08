import GraphPolyNormal.ChordalCycles

namespace GraphPolyNormal.Chromatic
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)

def Separated (A B : Finset V) : Prop := ∀a∈A,∀b∈B,a≠b ∧ ¬G.Adj a b

omit [Fintype V] [DecidableEq V] in
private theorem sep_symm {A B : Finset V} (h : Separated G A B) : Separated G B A :=
  fun b hb a ha=>⟨(h a ha b hb).1.symm,fun e=>(h a ha b hb).2 e.symm⟩

private def Admissible (S A B : Finset V) : Prop :=
  A⊆S ∧ B⊆S ∧ A.Nonempty ∧ B.Nonempty ∧ Linked G A ∧ Linked G B ∧ Separated G A B

/-- The boundary of a maximal pair of anticomplete connected regions is
shared by the two regions and is a clique. -/
private theorem split_clique (ch : Chordal G) (S : Finset V) (K : Finset V)
    (clique : G.IsClique (K:Set V)) {x y : V} (hx:x∈S) (hy:y∈S) (ne:x≠y) (nonedge:¬G.Adj x y) :
    ∃ A B L : Finset V, A.Nonempty ∧ B.Nonempty ∧ A⊆S ∧ B⊆S ∧ L⊆S ∧
      (∀a∈A,a∉K) ∧ (∀b∈B,b∉A ∧ b∉L) ∧ (∀a∈A,a∉L) ∧ G.IsClique (L:Set V) ∧
      ∀a∈A,∀z∈S,G.Adj a z→z∈A ∪ L := by
  let pairs := (univ : Finset (Finset V × Finset V)).filter (fun p=>Admissible G S p.1 p.2)
  have good : Admissible G S {x} {y} := by
    refine ⟨singleton_subset_iff.mpr hx,singleton_subset_iff.mpr hy,singleton_nonempty _,singleton_nonempty _,
       linked_single G x,linked_single G y,?_⟩
    simpa only [Separated,mem_singleton,forall_eq] using And.intro ne nonedge
  obtain ⟨p,hp,maxi⟩ := exists_max_image pairs (fun p=>p.1.card+p.2.card)
    ⟨({x},{y}),mem_filter.mpr ⟨mem_univ _,good⟩⟩
  have orig := (mem_filter.mp hp).2
  have max0 {C D} (h : Admissible G S C D) : C.card+D.card≤p.1.card+p.2.card :=
    maxi (C,D) (mem_filter.mpr ⟨mem_univ _,h⟩)
  have oriented : ∃ A B,Admissible G S A B ∧ A.card+B.card=p.1.card+p.2.card ∧ ∀a∈A,a∉K := by
    by_cases hk : ∀a∈p.1,a∉K
    · exact ⟨_,_,orig,rfl,hk⟩
    · push Not at hk
      obtain ⟨u,ua,uk⟩:=hk
      obtain ⟨aS,bS,an,bn,al,bl,se⟩:=orig
      refine ⟨p.2,p.1,⟨bS,aS,bn,an,bl,al,sep_symm G se⟩,Nat.add_comm ..,?_⟩
      intro v vb vk
      exact (se u ua v vb).2 (clique uk vk (se u ua v vb).1)
  obtain ⟨A,B,⟨aS,bS,an,bn,al,bl,se⟩,tot,offK⟩:=oriented
  let L := S.filter (fun z=>z∉A ∧ Touch G z A)
  have outside {z} (hz:z∈L) : z∉B := by
    obtain ⟨a,ha,edge⟩ := (mem_filter.mp hz).2.2
    exact fun h=>(se a ha z h).2 edge.symm
  have both {z} (hz:z∈L) : Touch G z B := by
    obtain ⟨zs,za,touch⟩:=mem_filter.mp hz
    by_contra nb
    have clean : Separated G (insert z A) B := by
      intro a ha b hb
      rcases mem_insert.mp ha with rfl|ha
      · exact ⟨fun eq=>outside hz (eq ▸ hb),fun edge=>nb ⟨b,hb,edge⟩⟩
      · exact se a ha b hb
    have bigger := max0 (C:=insert z A) (D:=B) ⟨insert_subset zs aS,bS,insert_nonempty ..,bn,
      linked_add G al touch,bl,clean⟩
    rw [card_insert_of_notMem za,←tot] at bigger; omega
  have cli : G.IsClique (L:Set V) := by
    intro a ha b hb neq
    by_contra far
    obtain ⟨P,pa⟩:=arm_from_region G al neq far (mem_filter.mp ha).2.2 (mem_filter.mp hb).2.2
    obtain ⟨Q,pb⟩:=arm_from_region G bl neq far (both ha) (both hb)
    obtain ⟨x,y,xp,yq,eq|edge⟩:=ch a b P Q
    · exact (se x (pa _ xp) y (pb _ yq)).1 eq
    · exact (se x (pa _ xp) y (pb _ yq)).2 edge
  refine ⟨A,B,L,an,bn,aS,bS,filter_subset ..,offK,?_,?_,cli,?_⟩
  · intro b hb; exact ⟨fun ha=>(se b ha b hb).1 rfl,fun hl=>outside hl hb⟩
  · intro a ha hl; exact (mem_filter.mp hl).2.1 ha
  · intro a ha z hz adj; by_cases za:z∈A
    · exact mem_union_left _ za
    · exact mem_union_right _ (mem_filter.mpr ⟨hz,za,⟨a,ha,adj.symm⟩⟩)

private theorem simplicial_outside (ch : Chordal G) (S K : Finset V) (Ksub:K⊆S)
    (proper : ∃v∈S,v∉K) (Kclique:G.IsClique (K:Set V)) :
    ∃v∈S,v∉K ∧ ∀a∈S,∀b∈S,G.Adj v a→G.Adj v b→a≠b→G.Adj a b := by
  generalize eq:S.card=n
  induction n using Nat.strong_induction_on generalizing S K with
  | h n ih=>
    by_cases all:G.IsClique (S:Set V)
    · obtain ⟨v,vs,vk⟩:=proper
      exact ⟨v,vs,vk,fun _ ha _ hb _ _ diff=>all ha hb diff⟩
    · change ¬(∀ ⦃x⦄, x∈S → ∀ ⦃y⦄,y∈S → x≠y → G.Adj x y) at all
      push Not at all
      obtain ⟨x,hx,y,hy,xy,noedge⟩:=all
      obtain ⟨A,B,L,an,bn,aS,bS,lS,offK,offB,offA,Lclique,allN⟩ :=
        split_clique G ch S K Kclique hx hy xy noedge
      let U := A ∪ L
      have sub : U⊆S := union_subset aS lS
      have ps : U ⊂ S := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨sub,?_⟩
        obtain ⟨b,hb⟩:=bn
        intro eq; have hu : b∈U := eq ▸ bS hb
        exact (mem_union.mp hu).elim (offB b hb).1 (offB b hb).2
      obtain ⟨v,hv,vl,loc⟩ := ih _ (by rw [←eq]; exact card_lt_card ps) U L
        (subset_union_right) (an.imp (fun a ha=>⟨mem_union_left _ ha,offA a ha⟩)) Lclique rfl
      have va : v∈A := (mem_union.mp hv).resolve_right vl
      exact ⟨v,sub hv,offK v va,fun a ha b hb av bv neq=>loc _ (allN v va a ha av) _ (allN v va b hb bv) av bv neq⟩

theorem chordal_elimination (ch : Chordal G) : HasElimination G := by
  intro S ne
  obtain ⟨v,mem,_,simplicial⟩:=simplicial_outside G ch S ∅ (empty_subset S)
    (ne.imp (fun x h=>⟨h,notMem_empty x⟩)) (by simp)
  exact ⟨v,mem,simplicial⟩

theorem chordal_splits (ch : Chordal G) : (polynomial G).Splits :=
  elimination_splits G (chordal_elimination G ch)

open Filter Asymptotics in
theorem remark4_3 {W : ℕ→Type*} [∀n,Fintype (W n)] [∀n,DecidableEq (W n)] (H : (n:ℕ)→SimpleGraph (W n))
    (ch : ∀n,Chordal (H n)) (live : ∀ᶠ n in atTop,0<Graphs.rankSize (H n))
    (small : (fun n=>((H n).edgeFinset.card:ℝ)) =o[atTop] (fun n=>(Graphs.rankSize (H n):ℝ)^2)) :
    Normal (fun n=>unsignedRow (polynomial (H n))) :=
  Graphs.theorem4_4 H (fun n=>chordal_splits _ (ch n)) live small

end
end GraphPolyNormal.Chromatic
