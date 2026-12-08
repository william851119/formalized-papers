import BrownErdosSos.TripleSeed

namespace BrownErdosSos.Triple
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] (S : Seed V 3 2) (B : Graph (Next S))

def old := S.E.filter fun e=>liftSet S e∈B
def ends (p : Pair S) := p.val.filter fun v=>wing S p v∈B
def active := univ.filter fun p=>(ends S B p).Nonempty
def single := (active S B).filter fun p=>(ends S B p).card=1
def used := (active S B).biUnion (ends S B)

theorem end_subset (p : Pair S) : ends S B p⊆p.val := filter_subset ..
theorem end_used {p : Pair S} {v : V} (hv : v∈ends S B p) : v∈used S B :=
  mem_biUnion.mpr ⟨p,mem_filter.mpr ⟨mem_univ _,v,hv⟩,hv⟩
theorem active_iff {p : Pair S} : p∈active S B ↔ (ends S B p).Nonempty := by simp [active]
theorem end_eq {p : Pair S} (hp : p∈active S B) (hn : p∉single S B) : ends S B p=p.val := by
  have c := (card_le_card (end_subset S B p)).trans_eq (pair_card S p)
  have lo := card_pos.mpr ((active_iff S B).mp hp)
  have notOne : (ends S B p).card≠1 := fun h=>hn (mem_filter.mpr ⟨hp,h⟩)
  apply eq_of_subset_of_card_le (end_subset S B p)
  rw [pair_card]
  omega

theorem edges_decompose (sub : B⊆nextEdges S) :
    B=lifted S (old S B)∪(active S B).biUnion (fun p=>(ends S B p).image (wing S p)) := by
  apply Subset.antisymm
  · intro x hx
    rcases edge_cases S (sub hx) with ⟨e,he,rfl⟩|⟨p,v,hv,rfl⟩
    · exact mem_union_left _ (mem_image_of_mem _ (mem_filter.mpr ⟨he,hx⟩))
    · have vp : v∈ends S B p := mem_filter.mpr ⟨hv,hx⟩
      exact mem_union_right _ (mem_biUnion.mpr ⟨p,(active_iff S B).mpr ⟨v,vp⟩,mem_image_of_mem _ vp⟩)
  · intro x hx
    rcases mem_union.mp hx with e|e
    · obtain ⟨z,hz,rfl⟩ := mem_image.mp e
      exact (mem_filter.mp hz).2
    · obtain ⟨p,_,z⟩ := mem_biUnion.mp e
      obtain ⟨u,hu,rfl⟩ := mem_image.mp z
      exact (mem_filter.mp hu).2

theorem count_edges (sub : B⊆nextEdges S) :
    B.card+(single S B).card=(old S B).card+2*(active S B).card := by
  let P := active S B
  let D (p : Pair S) := (ends S B p).image (wing S p)
  have inc (p) : D p⊆diamond S p := image_subset_image (end_subset S B p)
  have dis : Disjoint (lifted S (old S B)) (P.biUnion D) :=
    (old_new_edges S).mono (image_subset_image (filter_subset ..))
      (fun _ h=>by obtain ⟨p,_,hp⟩ := mem_biUnion.mp h; exact mem_biUnion.mpr ⟨p,mem_univ _,inc p hp⟩)
  have apart : (P : Set (Pair S)).PairwiseDisjoint D := fun p _ q _ ne=>(diamond_disjoint S ne).mono (inc p) (inc q)
  have sizes (p : Pair S) : (D p).card=(ends S B p).card :=
    card_image_of_injective _ (fun _ _ h=>(wing_injective S h).2)
  have count := congrArg card (edges_decompose S B sub)
  change B.card=(lifted S (old S B)∪P.biUnion D).card at count
  rw [card_union_of_disjoint dis,card_biUnion apart,lifted,card_image_of_injective _ (lift_injective S)] at count
  have extra : ∑ p∈P, ((D p).card+if (ends S B p).card=1 then 1 else 0)=P.card*2 := by
    apply sum_const_nat
    intro p hp
    rw [sizes]
    by_cases one : (ends S B p).card=1
    · simp [one]
    · have eq := end_eq S B hp (fun h=>one (mem_filter.mp h).2)
      rw [if_neg one,eq,pair_card,Nat.add_zero]
  rw [sum_add_distrib] at extra
  have singles : (∑ p∈P,if (ends S B p).card=1 then 1 else 0)=(single S B).card := by
    rw [←sum_filter]
    simp [single,P]
  rw [singles] at extra
  change B.card+_=_+2*P.card
  omega

theorem vertices_decompose (sub : B⊆nextEdges S) :
    vertices B=liftSet S (vertices (old S B)∪used S B)∪(active S B).biUnion (fresh S) := by
  ext z
  rcases z with v|⟨p,b⟩
  · simp only [mem_union,inl_lift,mem_biUnion,inl_fresh,and_false,exists_false,or_false]
    constructor
    · intro hv
      obtain ⟨x,hx,vx⟩ := mem_vertices.mp hv
      rcases edge_cases S (sub hx) with ⟨e,he,rfl⟩|⟨q,u,hu,rfl⟩
      · exact Or.inl (mem_vertices.mpr ⟨e,mem_filter.mpr ⟨he,hx⟩,(inl_lift ..).mp vx⟩)
      · obtain rfl := (inl_wing ..).mp vx
        exact Or.inr (end_used S B (mem_filter.mpr ⟨hu,hx⟩))
    · rintro (vold|vnew)
      · obtain ⟨e,he,ve⟩ := mem_vertices.mp vold
        exact mem_vertices.mpr ⟨_,(mem_filter.mp he).2,(inl_lift ..).mpr ve⟩
      · obtain ⟨q,_,vq⟩ := mem_biUnion.mp vnew
        exact mem_vertices.mpr ⟨_,(mem_filter.mp vq).2,(inl_wing S v v q).mpr rfl⟩
  · simp only [mem_union,inr_lift,false_or,mem_biUnion,inr_fresh]
    constructor
    · intro hv
      obtain ⟨x,hx,vx⟩ := mem_vertices.mp hv
      rcases edge_cases S (sub hx) with ⟨e,_,rfl⟩|⟨q,u,hu,rfl⟩
      · exact (inr_lift S _ _ vx).elim
      · obtain rfl := (inr_wing ..).mp vx
        exact ⟨_,(active_iff S B).mpr ⟨u,mem_filter.mpr ⟨hu,hx⟩⟩,rfl⟩
    · rintro ⟨_,hp,rfl⟩
      obtain ⟨u,hu⟩ := (active_iff S B).mp hp
      exact mem_vertices.mpr ⟨_,(mem_filter.mp hu).2,(inr_wing ..).mpr rfl⟩

theorem count_vertices (sub : B⊆nextEdges S) :
    (vertices B).card=(vertices (old S B)).card+(used S B\vertices (old S B)).card+2*(active S B).card := by
  have dis (U : Finset V) : Disjoint (liftSet S U) ((active S B).biUnion (fresh S)) := by
    apply disjoint_left.mpr
    intro x h h'
    obtain ⟨p,_,y⟩ := mem_biUnion.mp h'
    exact disjoint_left.mp (lift_fresh_disjoint S U p) h y
  have apart : ((active S B) : Set (Pair S)).PairwiseDisjoint (fresh S) := by
    intro p _ q _ ne
    apply disjoint_left.mpr
    rintro (v|⟨a,i⟩) h h'
    · exact inl_fresh S v p h
    · exact ne (((inr_fresh ..).mp h).symm.trans ((inr_fresh ..).mp h'))
  rw [vertices_decompose S B sub,card_union_of_disjoint (dis _),card_lift,card_biUnion apart]
  simp only [card_fresh,sum_const,nsmul_eq_mul,Nat.cast_id]
  have eq := card_sdiff_add_card (used S B) (vertices (old S B))
  rw [union_comm] at eq
  omega

/-- Equation (11), expressed without truncated subtraction. -/
theorem equation11 (sub : B⊆nextEdges S) :
    (vertices B).card+(old S B).card = B.card+(vertices (old S B)).card+
      (used S B\vertices (old S B)).card+(single S B).card := by
  have h := count_edges S B sub
  have v := count_vertices S B sub
  omega

end
end BrownErdosSos.Triple
