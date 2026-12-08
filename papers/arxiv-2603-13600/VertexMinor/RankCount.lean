import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace VertexMinor
open Finset SimpleGraph Matrix
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- All ranks in the graph-counting estimate are over the binary field. -/
def graphRank (G : SimpleGraph V) : ℕ := (G.adjMatrix (ZMod 2)).rank

def rankClass (V : Type*) [Fintype V] [DecidableEq V] (a : ℕ) : Finset (SimpleGraph V) :=
  univ.filter fun G => graphRank G=a

theorem rank_zero_iff (G : SimpleGraph V) : graphRank G=0 ↔ G=⊥ := by
  constructor
  · intro h
    let M := G.adjMatrix (ZMod 2)
    have range : LinearMap.range M.mulVecLin=⊥ := Submodule.finrank_eq_zero.mp h
    have zero := LinearMap.range_eq_bot.mp range
    have hz : M=0 := by
      apply Matrix.ext_of_mulVec_single
      intro j
      change M.mulVecLin (Pi.single j 1)=_
      rw [zero]
      ext i
      simp [Matrix.col]
    ext i j
    simp only [bot_adj,iff_false]
    intro adj
    have entry := congrArg (fun M : Matrix V V (ZMod 2) => M i j) hz
    simp [M,adjMatrix_apply,adj] at entry
  · rintro rfl
    unfold graphRank
    trans (0 : Matrix V V (ZMod 2)).rank
    · congr 1
      ext
      simp [adjMatrix_apply]
    · exact Matrix.rank_zero

theorem rankClass_zero : rankClass V 0={⊥} := by
  ext G
  simp [rankClass,rank_zero_iff]

/-- The printed upper bound in Theorem 2.2, including its rank-zero case. -/
def PrintedRankBound : Prop :=
  ∀ s : ℕ, 0<s → ∀ a : ℕ, ((rankClass (Fin s) a).card:ℝ) ≤ (2:ℝ)^((s:ℝ)*a-2)

theorem not_printedRankBound : ¬PrintedRankBound := by
  intro h
  have impossible := h 1 (by decide) 0
  rw [rankClass_zero] at impossible
  norm_num at impossible

end
end VertexMinor
