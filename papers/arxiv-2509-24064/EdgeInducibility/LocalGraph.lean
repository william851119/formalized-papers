import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fin.Basic
import Mathlib.Order.RelClasses

namespace EdgeInducibility
open Finset
open scoped Classical

/-- A loopless multigraph with a sign on each end of each edge. Multiplicity at a pair
of signed endpoints counts all edges of that sign pattern, including parallel edges. -/
structure LocalGraph (V : Type*) where
  mult : (V×Bool)→(V×Bool)→ℕ
  symm : ∀ x y,mult x y=mult y x
  loopless : ∀ (v : V) i j,mult (v,i) (v,j)=0

namespace LocalGraph
variable {V W : Type*} (G : LocalGraph V)

/-- A local isomorphism can interchange the two signs independently at every vertex. -/
structure Iso (G : LocalGraph V) (H : LocalGraph W) where
  vertex : V ≃ W
  signs : V → Bool ≃ Bool
  preserves : ∀ u v i j,G.mult (u,i) (v,j)=H.mult (vertex u,signs u i) (vertex v,signs v j)

/-- Definition 4.2. Retaining the signed endpoints gives the graphification's edge multiplicities. -/
def graphification (x y : V×Bool) := G.mult x y

/-- Definition 4.4. The tail uses its recorded sign and the head uses its opposite. -/
def doubleMultiplicity (x y : V×Bool) := G.mult x (y.1,!y.2)
def Arc (x y : V×Bool) := 0<G.doubleMultiplicity x y

/-- Definition 4.5. A positive-length closed walk traverses an incident edge at each
step and changes sign between arrival and departure at the next vertex. -/
def AlternatingClosed : Prop :=
  ∃ (k : ℕ) (v : Fin (k+1)→V) (outgoing incoming : Fin (k+1)→Bool),
    (∀i,0<G.mult (v i,outgoing i) (v (i+1),incoming i)) ∧
    (∀i,incoming i≠outgoing (i+1))

def Acyclic : Prop := ¬G.AlternatingClosed

/-- A directed cyclic walk, with repeated vertices permitted. -/
def DirectedClosed {X : Type*} (R : X→X→Prop) : Prop :=
  ∃ (k : ℕ) (v : Fin (k+1)→X),∀i,R (v i) (v (i+1))

theorem alternating_iff_double : G.AlternatingClosed ↔ DirectedClosed G.Arc := by
  constructor
  · rintro ⟨k,v,o,a,edges,alt⟩
    refine ⟨k,fun i=>(v i,o i),fun i=>?_⟩
    have flip : a i=!(o (i+1)) := by
      have h := alt i
      cases e : a i <;> cases f : o (i+1) <;> simp_all
    simpa only [Arc,doubleMultiplicity,←flip] using edges i
  · rintro ⟨k,w,arc⟩
    refine ⟨k,fun i=>(w i).1,fun i=>(w i).2,fun i=>!(w (i+1)).2,arc,?_⟩
    intro i
    change (!((w (i+1)).2)) ≠ (w (i+1)).2
    cases (w (i+1)).2 <;> decide

/-- Proposition 4.6. A locally directed graph is acyclic exactly when its double cover is. -/
theorem proposition4_6 : G.Acyclic ↔ ¬DirectedClosed G.Arc := not_congr G.alternating_iff_double

/-- Definition 4.7. The rank orders all vertices; the forward sign at each vertex is
the sign of every incident edge to a later vertex. -/
structure TopologicalOrder (G : LocalGraph V) where
  rank : V ↪ ℕ
  forward : V→Bool
  signs : ∀ u v i j,rank u<rank v → 0<G.mult (u,i) (v,j) → i=forward u

end LocalGraph
end EdgeInducibility
