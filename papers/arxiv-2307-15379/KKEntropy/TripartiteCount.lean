import KKEntropy.Tripartite

namespace KKEntropy.Questions.Tripartite
open Finset
open scoped Classical
noncomputable section
variable {n : ℕ}

private theorem right_card (i : Fin 3) : Fintype.card {j : Fin 3 // j≠i}=2 := by
  rw [Fintype.card_subtype_compl (fun j => j=i)]; simp

theorem four_size (g : GoodIndex n) : (four g).card=4 := by
  rw [four,card_union_of_disjoint,card_image_of_injective _,card_univ,right_card,pair_size]
  · intro j l eq
    exact Subtype.ext (congrArg Prod.fst eq)
  · apply disjoint_left.mpr
    rintro ⟨i,x⟩ h h'
    obtain ⟨j,_,eq⟩ := mem_image.mp h'
    exact j.property ((congrArg Prod.fst eq).trans (mem_pairEdge.mp h).1)

private theorem rest {P : ↥((univ : Finset (Fin n)).powersetCard 2)} {x} (hx : x∈P.val) :
    ∃ y,∀ z,z∈P.val ∧ z≠x ↔ z=y := by
  obtain ⟨y,eq⟩ := card_eq_one.mp (show (P.val.erase x).card=1 by
    rw [card_erase_of_mem hx,mem_powersetCard_univ.mp P.property])
  exact ⟨y,fun z => by rw [and_comm,←mem_erase,eq,mem_singleton]⟩

theorem four_valid (g : GoodIndex n) : four g∈fourSets (pairs n) (triples n) := by
  apply mem_filter.mpr
  refine ⟨mem_powersetCard_univ.mpr (four_size g),?_⟩
  simp only [goodFour,decide_eq_true_eq]
  refine ⟨_,mem_image.mpr ⟨(g.1,g.2.1),mem_univ _,rfl⟩,subset_union_left,?_⟩
  rintro ⟨i,x⟩ hx
  obtain ⟨rfl,mem⟩ := mem_pairEdge.mp hx
  obtain ⟨y,hy⟩ := rest mem
  let f (j : Fin 3) := if ne : j=g.1 then y else g.2.2 ⟨j,ne⟩
  apply mem_image.mpr
  refine ⟨f,mem_univ _,?_⟩
  ext ⟨j,z⟩
  by_cases eq : j=g.1
  · subst j
    rw [mem_transversal,mem_erase,mem_four_own]
    rw [show f g.1=y by simp [f]]
    change z=y ↔ (g.1,z)≠(g.1,x) ∧ z∈g.2.1.val
    simpa [and_comm] using (hy z).symm
  · simp [mem_four_other g eq,f,eq]

theorem valid_four {D : Finset (Vertex n)} (hD : D∈fourSets (pairs n) (triples n)) :
    ∃ g : GoodIndex n,four g=D := by
  have good := (mem_filter.mp hD).2
  simp only [goodFour,decide_eq_true_eq] at good
  obtain ⟨P,hP,sub,facet⟩ := good
  obtain ⟨⟨i,Q⟩,_,rfl⟩ := mem_image.mp hP
  obtain ⟨x,hx⟩ := card_pos.mp (show 0<Q.val.card by rw [mem_powersetCard_univ.mp Q.property]; decide)
  have vx : (i,x)∈pairEdge (i,Q) := mem_pairEdge.mpr ⟨rfl,hx⟩
  obtain ⟨f,_,eq⟩ := mem_image.mp (facet _ vx)
  let g : GoodIndex n := ⟨i,(Q,fun j => f j.val)⟩
  refine ⟨g,?_⟩
  have image (j : Fin 3) (z : Fin n) : z=f j ↔ (j,z)≠(i,x) ∧ (j,z)∈D := by
    rw [←mem_transversal,eq,mem_erase]
  have part : f i∈Q.val := by
    obtain ⟨y,hy⟩ := rest hx
    have prop := (hy y).mpr rfl
    have vy := sub (mem_pairEdge.mpr (show i=i ∧ y∈Q.val from ⟨rfl,prop.1⟩))
    have fy := (image i y).mpr ⟨by simpa using prop.2,vy⟩
    exact fy ▸ prop.1
  ext ⟨j,z⟩
  by_cases e : j=i
  · subst j
    change (g.1,z)∈four g ↔ _
    rw [mem_four_own]
    refine ⟨fun hz => sub (mem_pairEdge.mpr ⟨rfl,hz⟩),?_⟩
    intro hz
    by_cases t : z=x
    · exact t ▸ hx
    · have fz := (image i z).mpr ⟨by simpa using t,hz⟩
      exact fz ▸ part
  · rw [mem_four_other g e]
    change z=f j ↔ _
    rw [image]; simp [e]

theorem four_count (n : ℕ) : (fourSets (pairs n) (triples n)).card=3*n.choose 2*n^2 := by
  have eq : fourSets (pairs n) (triples n)=univ.image four := by
    ext D
    constructor
    · intro h
      obtain ⟨g,rfl⟩ := valid_four h
      exact mem_image.mpr ⟨g,mem_univ _,rfl⟩
    · intro h
      obtain ⟨g,_,rfl⟩ := mem_image.mp h
      exact four_valid g
  rw [eq,card_image_of_injective _ four_injective,card_univ,index_count]

end
end KKEntropy.Questions.Tripartite
