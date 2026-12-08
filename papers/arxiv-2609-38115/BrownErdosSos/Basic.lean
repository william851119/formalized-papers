import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.EquivFin

namespace BrownErdosSos
open Finset
open scoped Classical
noncomputable section
variable {V : Type*}

/-- A simple hypergraph is its finite set of distinct edges. -/
abbrev Graph (V : Type*) := Finset (Finset V)

def vertices (H : Graph V) : Finset V := H.biUnion id
def Uniform (H : Graph V) (r : ℕ) : Prop := ∀e∈H,e.card=r

/-- No exactly k distinct edges span at most s vertices. -/
def Free (H : Graph V) (s k : ℕ) : Prop := ∀B⊆H,B.card=k → s<(vertices B).card

theorem vertices_mono {B H : Graph V} (sub : B⊆H) : vertices B⊆vertices H := by
  intro v hv
  obtain ⟨e,he,ve⟩ := mem_biUnion.mp hv
  exact mem_biUnion.mpr ⟨e,sub he,ve⟩

theorem mem_vertices {H : Graph V} {v : V} : v∈vertices H ↔ ∃e∈H,v∈e := mem_biUnion

theorem edge_subset_vertices {H : Graph V} {e : Finset V} (he : e∈H) : e⊆vertices H :=
  fun _ hv=>mem_vertices.mpr ⟨e,he,hv⟩

theorem Free.mono {H B : Graph V} {s k} (free : Free H s k) (sub : B⊆H) : Free B s k :=
  fun _ f h=>free _ (f.trans sub) h

theorem Uniform.mono {H B : Graph V} {r} (un : Uniform H r) (sub : B⊆H) : Uniform B r :=
  fun e h=>un e (sub h)

def shadow (H : Graph V) (t : ℕ) : Graph V := H.biUnion (fun e=>e.powersetCard t)

/-- Definition 2.1 uses nonempty subgraphs, also for the one-edge case. -/
def Realizes (B : Graph V) (d t a : ℕ) : Prop :=
  0<a ∧ ∃C⊆B,C.card=a ∧ (vertices C).card≤d*a+t

/-- The paper's remainder in {1,...,b}; for b dividing positive k it equals b. -/
def remSize (k b : ℕ) := (k-1)%b+1

def Block (B : Graph V) (d t k : ℕ) : Prop :=
  0<B.card ∧ B.card<k ∧ (vertices B).card<d*B.card+t ∧ Realizes B d t (remSize k B.card)

def Clean (H : Graph V) (d t k : ℕ) : Prop := ∀B⊆H,¬Block B d t k

def StrictFree (H : Graph V) (d t k : ℕ) : Prop :=
  Free H (d*k+t) k ∧ ∀a,2≤a → a<k → Free H (d*a+t-1) a

/-- Exact finite extremum over all simple r-graphs on the labelled n-set. -/
def maximum (r n : ℕ) (admit : Graph (Fin n)→Prop) : ℕ :=
  (((univ : Finset (Fin n)).powersetCard r).powerset.filter admit).sup card

def f (r n s k : ℕ) := maximum r n (fun H=>Free H s k)

def g (r t k n : ℕ) := maximum r n (fun H=>Free H ((r-t)*k+t) k ∧ Clean H (r-t) t k)

def xi (r t k n : ℕ) := maximum r n (fun H=>StrictFree H (r-t) t k)

theorem le_maximum {r n : ℕ} {admit : Graph (Fin n)→Prop} (H : Graph (Fin n))
    (un : Uniform H r) (ok : admit H) : H.card≤maximum r n admit := by
  apply Finset.le_sup (f:=card)
  exact mem_filter.mpr ⟨mem_powerset.mpr (fun e he=>mem_powersetCard.mpr ⟨subset_univ _,un _ he⟩),ok⟩

theorem maximum_le {r n b : ℕ} {admit : Graph (Fin n)→Prop}
    (bound : ∀H : Graph (Fin n),Uniform H r → admit H → H.card≤b) : maximum r n admit≤b := by
  apply Finset.sup_le
  intro H h
  obtain ⟨mem,ok⟩ := mem_filter.mp h
  exact bound H (fun e he=>(mem_powersetCard.mp (mem_powerset.mp mem he)).2) ok

theorem xi_le_f (r t k n : ℕ) : xi r t k n≤f r n ((r-t)*k+t) k :=
  maximum_le (fun H un h=>le_maximum H un h.1)

end
end BrownErdosSos
