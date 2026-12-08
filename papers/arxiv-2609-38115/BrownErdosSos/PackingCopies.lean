import BrownErdosSos.Seeds
import Mathlib.Data.Finset.Card

namespace BrownErdosSos.Packing
open Finset
open scoped Classical
noncomputable section
variable {V W : Type*}

def relabel (f : V ↪ W) (E : Graph V) : Graph W := E.map (Finset.mapEmbedding f).toEmbedding

@[simp] theorem card_relabel (f : V ↪ W) (E : Graph V) : (relabel f E).card=E.card := card_map ..

theorem vertices_relabel (f : V ↪ W) (E : Graph V) : vertices (relabel f E)=(vertices E).map f := by
  ext y
  constructor
  · intro h
    obtain ⟨e,he,hy⟩ := mem_vertices.mp h
    obtain ⟨a,ha,rfl⟩ := mem_map.mp he
    obtain ⟨x,hx,rfl⟩ := mem_map.mp hy
    exact mem_map.mpr ⟨x,mem_vertices.mpr ⟨a,ha,hx⟩,rfl⟩
  · intro h
    obtain ⟨x,hx,rfl⟩ := mem_map.mp h
    obtain ⟨e,he,xe⟩ := mem_vertices.mp hx
    exact mem_vertices.mpr ⟨e.map f,mem_map.mpr ⟨e,he,rfl⟩,mem_map.mpr ⟨x,xe,rfl⟩⟩

theorem subset_relabel {f : V ↪ W} {H : Graph W} {E : Graph V} (sub : H⊆relabel f E) :
    ∃ T⊆E,relabel f T=H := by
  let T := E.filter (fun e=>e.map f∈H)
  refine ⟨T,filter_subset ..,?_⟩
  ext e
  constructor
  · intro h
    obtain ⟨a,ha,rfl⟩ := mem_map.mp h
    exact (mem_filter.mp ha).2
  · intro h
    obtain ⟨a,ha,rfl⟩ := mem_map.mp (sub h)
    exact mem_map.mpr ⟨a,mem_filter.mpr ⟨ha,h⟩,rfl⟩

theorem uniform_relabel (f : V ↪ W) {E : Graph V} {r : ℕ} (un : Uniform E r) : Uniform (relabel f E) r := by
  intro e h
  obtain ⟨v,hv,rfl⟩ := mem_map.mp h
  change (v.map f).card=r
  simpa using un v hv

theorem free_relabel (f : V ↪ W) {E : Graph V} {s k : ℕ} (free : Free E s k) :
    Free (relabel f E) s k := by
  intro H sub cnt
  obtain ⟨T,subT,rfl⟩ := subset_relabel sub
  simpa [vertices_relabel] using free T subT (by simpa using cnt)

theorem strict_relabel (f : V ↪ W) {E : Graph V} {d t k : ℕ} (strict : StrictFree E d t k) :
    StrictFree (relabel f E) d t k :=
  ⟨free_relabel f strict.1,fun l hl hk=>free_relabel f (strict.2 l hl hk)⟩

theorem has_reserved [Fintype V] {r t : ℕ} (S : Seed V r t) (fit : t≤r) :
    S.J.Nonempty := by
  obtain ⟨e,he⟩ := S.nonemptyE
  obtain ⟨p,hp,size⟩ := exists_subset_card_eq (s:=e) (show t≤e.card from (S.uniformE e he) ▸ fit)
  exact ⟨p,S.reserved (mem_biUnion.mpr ⟨e,he,mem_powersetCard.mpr ⟨hp,size⟩⟩)⟩

theorem shadow_reserved [Fintype V] {r t : ℕ} (S : Seed V r t) (f : V ↪ W) :
    shadow (relabel f S.E) t⊆relabel f S.J := by
  intro p h
  obtain ⟨e,he,hp⟩ := mem_biUnion.mp h
  obtain ⟨sub,sz⟩ := mem_powersetCard.mp hp
  obtain ⟨a,ha,rfl⟩ := mem_map.mp he
  let Q := a.filter (fun x=>f x∈p)
  have eq : Q.map f=p := by
    ext y
    constructor
    · intro hy; obtain ⟨x,hx,rfl⟩ := mem_map.mp hy; exact (mem_filter.mp hx).2
    · intro hy; obtain ⟨x,hx,rfl⟩ := mem_map.mp (sub hy)
      exact mem_map.mpr ⟨x,mem_filter.mpr ⟨hx,hy⟩,rfl⟩
  have card : Q.card=t := by simpa [←eq] using sz
  exact mem_map.mpr ⟨Q,S.reserved (mem_biUnion.mpr ⟨a,ha,mem_powersetCard.mpr ⟨filter_subset ..,card⟩⟩),eq⟩

/-- Disjoint reserved sets in the auxiliary matching force disjoint families of original edges. -/
theorem edge_disjoint [Fintype V] {r t : ℕ} (S : Seed V r t) (fit : t≤r) (f g : V ↪ W)
    (matching : Disjoint (relabel f S.J) (relabel g S.J)) : Disjoint (relabel f S.E) (relabel g S.E) := by
  rw [Finset.disjoint_left] at matching ⊢
  intro e ef eg
  obtain ⟨p,sub,sz⟩ := exists_subset_card_eq (s:=e) (show t≤e.card from (uniform_relabel f S.uniformE e ef) ▸ fit)
  exact matching (shadow_reserved S f (mem_biUnion.mpr ⟨e,ef,mem_powersetCard.mpr ⟨sub,sz⟩⟩))
    (shadow_reserved S g (mem_biUnion.mpr ⟨e,eg,mem_powersetCard.mpr ⟨sub,sz⟩⟩))

end
end BrownErdosSos.Packing
