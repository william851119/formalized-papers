import BrownErdosSos.TriplePeel

namespace BrownErdosSos.Triple
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} {H B : Graph V} {k : ℕ}

def projected (H B : Graph V) := (touching H B).image (project B)

theorem project_batch {A : Graph V} (ha : A⊆projected H B) :
    ∃C⊆H,Disjoint B C ∧ C.card=A.card ∧ vertices C\vertices B=vertices A := by
  obtain ⟨C,sub,im,inj⟩ := Ramsey.select_preimages (touching H B) (project B) ha
  have size := card_image_of_injOn inj
  rw [im] at size
  refine ⟨C,fun e he=>(touch_data (sub he)).1,
    disjoint_left.mpr fun e eb ec=>(touch_data (sub ec)).2.1 eb,size.symm,?_⟩
  rw [←im]
  ext x
  simp [vertices,project]
  grind

theorem projected_uniform (un : Uniform H 3) (f : Free H (k+2) k) (b : MaximalDefect H B k) :
    Uniform (projected H B) 2 := by
  intro e he
  obtain ⟨x,hx,rfl⟩ := mem_image.mp he
  exact project_size un f b hx

theorem component_fewer (un : Uniform H 3) (f : Free H (k+2) k) (b : MaximalDefect H B k)
    {A : Graph V} (sub : A⊆projected H B) (conn : TConnected 1 A) : B.card+A.card<k := by
  have low := b.bad.2.1
  by_contra! many
  obtain ⟨D,ds,dc,dn⟩ := conn.of_size (a:=k-B.card) (by omega) (by omega)
  obtain ⟨C,ch,dis,sz,vert⟩ := project_batch (ds.trans sub)
  have span : (vertices D).card≤D.card+1 := by
    simpa using dc.vertex_bound (d:=1) ((projected_uniform un f b).mono (ds.trans sub))
  exact no_full_extension f b ch dis (by omega) (by rw [vert,sz]; exact span)

theorem component_edges_le (un : Uniform H 3) (f : Free H (k+2) k) (b : MaximalDefect H B k)
    {A : Graph V} (sub : A⊆projected H B) (conn : TConnected 1 A) : A.card≤(vertices A).card := by
  have fit := component_fewer un f b sub conn
  obtain ⟨C,ch,dis,sz,vert⟩ := project_batch sub
  have ne := card_pos.mpr conn.nonempty
  by_contra! small
  exact no_extension f b ch dis (by omega) (by omega) (by rw [vert,sz]; omega)

theorem touching_count (un : Uniform H 3) (f : Free H (k+2) k) (b : MaximalDefect H B k) :
    (touching H B).card≤(vertices H\vertices B).card := by
  let G := projected H B
  let D := (exists_components G 1).some
  have sz : G.card=(touching H B).card := card_image_of_injOn (project_inj un f b)
  have sep : (D.parts : Set (Graph V)).PairwiseDisjoint vertices := by
    intro A a C c ne
    apply disjoint_left.mpr
    intro v va vc
    obtain ⟨e,ea,ve⟩ := mem_vertices.mp va
    obtain ⟨g,gc,vg⟩ := mem_vertices.mp vc
    have positive := card_pos.mpr ⟨v,mem_inter.mpr ⟨ve,vg⟩⟩
    exact (D.separate A a C c ne e ea g gc).not_ge positive
  have cover : D.parts.biUnion vertices⊆vertices H\vertices B := by
    intro v hv
    obtain ⟨A,ha,va⟩ := mem_biUnion.mp hv
    obtain ⟨e,he,ve⟩ := mem_vertices.mp va
    obtain ⟨x,hx,rfl⟩ := mem_image.mp (D.subset ha he)
    obtain ⟨vx,vb⟩ := mem_sdiff.mp ve
    exact mem_sdiff.mpr ⟨mem_vertices.mpr ⟨x,(touch_data hx).1,vx⟩,vb⟩
  calc
    _ = ∑ A∈D.parts,A.card := sz.symm.trans D.card_sum.symm
    _ ≤ ∑ A∈D.parts,(vertices A).card :=
      sum_le_sum fun A h=>component_edges_le un f b (D.subset h) (D.connected A h)
    _ = _ := (card_biUnion sep).symm
    _ ≤ _ := card_le_card cover

theorem peel_count (un : Uniform H 3) (f : Free H (k+2) k) (b : MaximalDefect H B k) :
    H.card≤(remains H B).card+B.card+((vertices H).card-(vertices B).card) := by
  have partition : H⊆(remains H B∪B)∪touching H B := by
    intro e he
    by_cases eb : e∈B
    · exact mem_union_left _ (mem_union_right _ eb)
    by_cases dis : Disjoint e (vertices B)
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨he,dis⟩))
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨he,eb⟩,dis⟩)
  have lost := (card_le_card partition).trans (card_union_le ..)
  have count := touching_count un f b
  rw [card_sdiff_of_subset (vertices_mono b.sub)] at count
  have ub := card_union_le (remains H B) B
  omega

theorem remain_vertices : vertices (remains H B)⊆vertices H\vertices B := by
  intro x h
  obtain ⟨e,he,ve⟩ := mem_vertices.mp h
  obtain ⟨inH,dis⟩ := mem_filter.mp he
  exact mem_sdiff.mpr ⟨mem_vertices.mpr ⟨e,inH,ve⟩,disjoint_left.mp dis ve⟩

end
end BrownErdosSos.Triple
