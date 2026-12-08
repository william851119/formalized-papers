import BrownErdosSos.Seeds
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod

namespace BrownErdosSos.Diamond
open Finset
open scoped Classical
noncomputable section

abbrev Vertex (t d : ℕ) := Fin t ⊕ (Bool×Fin d)

def core (t d : ℕ) : Finset (Vertex t d) := univ.map ⟨Sum.inl,Sum.inl_injective⟩

def wing (t d : ℕ) (side : Bool) : Finset (Vertex t d) :=
  univ.map ⟨fun x=>Sum.inr (side,x),fun _ _ h=>congrArg Prod.snd (Sum.inr.inj h)⟩

def edge (t d : ℕ) (i : Bool) := core t d∪wing t d i

def edges (t d : ℕ) : Graph (Vertex t d) := {edge t d false,edge t d true}

@[simp] theorem in_core_left (t d : ℕ) (a : Fin t) : Sum.inl a∈core t d := by simp [core]

@[simp] theorem not_in_core_right (t d : ℕ) (i : Bool) (a : Fin d) :
    Sum.inr (i,a)∉core t d := by simp [core]

@[simp] theorem not_in_wing_left (t d : ℕ) (a : Fin t) (i : Bool) :
    Sum.inl a∉wing t d i := by simp [wing]

@[simp] theorem in_wing_right (t d : ℕ) (i j : Bool) (a : Fin d) :
    Sum.inr (j,a)∈wing t d i ↔ i=j := by simp [wing]

theorem core_card (t d : ℕ) : (core t d).card=t := by simp [core]

theorem edge_card (t d : ℕ) (i : Bool) : (edge t d i).card=t+d := by
  have disj : Disjoint (core t d) (wing t d i) := by
    apply disjoint_left.mpr
    rintro (a|⟨j,a⟩) h <;> simp_all
  rw [edge,card_union_of_disjoint disj,core_card]
  simp [wing]

theorem inter_edges (t d : ℕ) : edge t d false∩edge t d true=core t d := by
  ext v
  rcases v with a|⟨j,a⟩ <;> simp [edge]

theorem two_edges (t d : ℕ) (hd : 0<d) : edge t d false≠edge t d true := by
  intro eq
  have mem : (Sum.inr (false,⟨0,hd⟩) : Vertex t d)∈edge t d false := by simp [edge]
  rw [eq] at mem
  simp [edge] at mem

theorem spanning (t d : ℕ) : vertices (edges t d)=univ := by
  apply eq_univ_of_forall
  rintro (a|⟨j,a⟩)
  · exact mem_vertices.mpr ⟨edge t d false,by simp [edges],by simp [edge]⟩
  · exact mem_vertices.mpr ⟨edge t d j,by cases j <;> simp [edges],by simp [edge]⟩

theorem uniform (t d : ℕ) : Uniform (edges t d) (t+d) := by
  intro e h
  rcases mem_insert.mp h with rfl|h
  · exact edge_card ..
  · exact (mem_singleton.mp h) ▸ edge_card t d true

def seed (r t : ℕ) (tr : t≤r) : Seed (Vertex t (r-t)) r t where
  E := edges t (r-t)
  J := shadow (edges t (r-t)) t
  nonemptyE := ⟨edge t (r-t) false,mem_insert_self ..⟩
  spanning := spanning ..
  uniformE := fun e he=>(uniform t (r-t) e he).trans (by omega)
  uniformJ := by
    intro p h
    simp only [shadow,mem_biUnion,mem_powersetCard] at h
    obtain ⟨_,_,_,card⟩ := h
    exact card
  reserved := Subset.rfl

end
end BrownErdosSos.Diamond
