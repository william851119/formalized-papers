import BoxDichotomy.CoverNodes
import BoxDichotomy.Basic

namespace BoxDichotomy.Cover
open Finset
open scoped Classical
noncomputable section
variable {X Y : Type*}

abbrev Tile (X Y : Type*) := Finset X × Finset Y

def complete (R : X→Y→Prop) (A : Tile X Y) := ∀x∈A.1,∀y∈A.2,R x y

def short (p q : ℕ) (A : Tile X Y) := A.1.card≤p ∧ A.2.card≤q

/-- A partial biclique denotes the induced original graph on its two listed vertex sets. -/
structure Certificate (R : X→Y→Prop) (p q : ℕ) where
  tiles : Finset (Tile X Y)
  good : ∀A∈tiles, complete R A ∨ short p q A
  covers : ∀x y,R x y→∃A∈tiles,x∈A.1 ∧ y∈A.2

def Certificate.swap {R : X→Y→Prop} {p q : ℕ} (C : Certificate R p q) :
    Certificate (fun y x=>R x y) q p where
  tiles := C.tiles.map (Equiv.prodComm _ _).toEmbedding
  good := by
    intro T h
    obtain ⟨S,hs,rfl⟩ := mem_map.mp h
    rcases C.good S hs with whole|small
    · exact Or.inl (fun y hy x hx=>whole x hx y hy)
    · exact Or.inr small.symm
  covers := by
    intro y x h
    obtain ⟨S,m,hx,hy⟩ := C.covers x y h
    exact ⟨S.swap,mem_map.mpr ⟨S,m,rfl⟩,hy,hx⟩

def Certificate.union {R S T : X→Y→Prop} {p q : ℕ} (A : Certificate R p q) (B : Certificate S p q)
    (eq : ∀x y,T x y↔R x y ∨ S x y) : Certificate T p q where
  tiles := A.tiles∪B.tiles
  good := by
    intro K h
    rcases mem_union.mp h with h|h
    · exact (A.good K h).imp (fun g x hx y hy=>(eq x y).mpr (Or.inl (g x hx y hy))) id
    · exact (B.good K h).imp (fun g x hx y hy=>(eq x y).mpr (Or.inr (g x hx y hy))) id
  covers := by
    intro x y inT
    rcases (eq x y).mp inT with ha|hb
    · obtain ⟨K,h,e⟩ := A.covers x y ha
      exact ⟨K,mem_union_left _ h,e⟩
    · obtain ⟨K,h,e⟩ := B.covers x y hb
      exact ⟨K,mem_union_right _ h,e⟩

def liftTile (U : Finset X) (V : Finset Y) : Tile U V ↪ Tile X Y :=
  ⟨fun T=>(T.1.map (Function.Embedding.subtype _),T.2.map (Function.Embedding.subtype _)),by
    intro A B eq
    exact Prod.ext (map_injective _ (congrArg Prod.fst eq)) (map_injective _ (congrArg Prod.snd eq))⟩

def weight (p q n m : ℕ) := n*q+m*p+p*q

/-- Chunk one finite vertex set into at most one plus its size divided by the permitted width. -/
theorem chunks (Y : Type*) [Fintype Y] (q : ℕ) (hq : 0<q) :
    ∃C : Finset (Finset Y), C.card≤Fintype.card Y/q+1 ∧ (∀S∈C,S.card≤q) ∧ ∀y,∃S∈C,y∈S := by
  let e := Fintype.equivFin Y
  let U (j : ℕ) := univ.filter (fun y=>(e y).val/q=j)
  let I := range (Fintype.card Y/q+1)
  refine ⟨I.image U,(card_image_le).trans_eq (card_range _),?_,?_⟩
  · rintro S h
    obtain ⟨j,_,rfl⟩ := mem_image.mp h
    exact bin_width e hq j
  · intro y
    let j := (e y).val/q
    have idx : j∈I := mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (e y).isLt.le))
    exact ⟨U j,mem_image.mpr ⟨j,idx,rfl⟩,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩

end
end BoxDichotomy.Cover
