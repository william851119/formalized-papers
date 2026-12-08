import GraphPolyNormal.GraphCounts
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

namespace GraphPolyNormal.ForestDet
open Matrix
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V]

/-- The adjacency matrix with prescribed diagonal entries. -/
def matrix (G : SimpleGraph V) (d : V→ℝ) : Matrix V V ℝ :=
  Matrix.of fun i j=>if i=j then d i else if G.Adj i j then 1 else 0

end
end GraphPolyNormal.ForestDet

namespace GraphPolyNormal.Subdivision
open SimpleGraph
variable {V : Type*} {G : SimpleGraph V}

/-- Insert one new vertex into each edge. Its two neighbors are the original
endpoints of that edge. -/
def graph (G : SimpleGraph V) : SimpleGraph (V ⊕ ↥G.edgeSet) where
  Adj
    | .inl v,.inr e => v∈e.val
    | .inr e,.inl v => v∈e.val
    | _,_ => False
  symm := ⟨fun a b=>by cases a <;> cases b <;> exact id⟩
  loopless := ⟨fun a=>by cases a <;> exact id⟩

def diagWeight (t : ℝ) : V ⊕ ↥G.edgeSet→ℝ := Sum.elim (fun _=>t) (fun _=>1)

theorem edge_weight (t : ℝ) {x y : V ⊕ ↥G.edgeSet} (adj : (graph G).Adj x y) :
    diagWeight (G:=G) t x*diagWeight (G:=G) t y=t := by
  cases x <;> cases y <;> first | contradiction | simp [diagWeight]

end GraphPolyNormal.Subdivision
