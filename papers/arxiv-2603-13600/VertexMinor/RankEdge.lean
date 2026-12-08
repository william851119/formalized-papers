import VertexMinor.RankCount
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

namespace VertexMinor
open Matrix SimpleGraph
open scoped Classical

/-- On the endpoints of any edge the principal submatrix exchanges the two
coordinates. Every nonempty graph has binary adjacency rank at least two. -/
theorem two_le_graphRank {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (h : G≠⊥) :
    2≤graphRank G := by
  obtain ⟨x,y,adj⟩ := G.ne_bot_iff_exists_adj.mp h
  let f : Fin 2→V := ![x,y]
  let M := (G.adjMatrix (ZMod 2)).submatrix f f
  have square : M*M=1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [M,f,mul_apply,Fin.sum_univ_two,adjMatrix_apply,adj,adj.symm]
  have unit : IsUnit M := ⟨⟨M,M,square,square⟩,rfl⟩
  have rank := M.rank_of_isUnit unit
  exact (by simpa using rank.symm.le : 2≤M.rank) |>.trans ((G.adjMatrix (ZMod 2)).rank_submatrix_le f f)

end VertexMinor
