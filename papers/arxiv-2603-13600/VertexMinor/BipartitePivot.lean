import VertexMinor.PivotFormula
import EvenDegeneracy.Random.Bits
import Mathlib.Algebra.CharP.Two

namespace VertexMinor.Bipartite
open EvenDegeneracy.Random Kernel Matrix SimpleGraph
open scoped Classical
noncomputable section
variable {V I J : Type*}

/-- Pivot on the edge uv, expressed by three local complementations. -/
def pivot (G : SimpleGraph V) (u v : V) := localCompl (localCompl (localCompl G u) v) u

private theorem keep_right (G : SimpleGraph V) (u z : V) : (localCompl G u).Adj z u ↔ G.Adj z u := by
  rw [(localCompl G u).adj_comm z u,G.adj_comm z u,at_pivot]

theorem pivot_on {G : SimpleGraph V} {u v : V} (edge : G.Adj u v) :
    (pivot G u v).Adj u v := by
  simpa only [pivot,at_pivot,keep_right] using edge

theorem pivot_left {G : SimpleGraph V} {u v x : V} (edge : G.Adj u v) (xu : x≠u) (xv : x≠v) :
    (pivot G u v).Adj u x ↔ G.Adj v x := by
  have uv := edge.ne
  simp only [pivot,at_pivot,localCompl_adj _ xu.symm,localCompl_adj _ xv.symm,
    localCompl_adj _ uv.symm,at_pivot,G.adj_comm v u,edge,true_and,true_iff]
  simp at *
  tauto

theorem pivot_right {G : SimpleGraph V} {u v x : V} (edge : G.Adj u v) (xu : x≠u) (xv : x≠v) :
    (pivot G u v).Adj v x ↔ G.Adj u x := by
  have uv := edge.ne
  have aux := pivot_left edge xu xv
  simp only [pivot,at_pivot] at aux
  rw [pivot,localCompl_adj _ xv.symm,at_pivot,keep_right,at_pivot,aux,localCompl_adj _ xv.symm]
  simp [edge]
  tauto

theorem pivot_outside {G : SimpleGraph V} {u v x y : V} (edge : G.Adj u v)
    (xu : x≠u) (xv : x≠v) (yu : y≠u) (yv : y≠v) (xy : x≠y) :
    of_adj (pivot G u v) x y = of_adj G x y +
      of_adj G x u*of_adj G y v + of_adj G x v*of_adj G y u := by
  have uv := edge.ne
  let a := of_adj G x u
  let b := of_adj G x v
  let c := of_adj G y u
  let d := of_adj G y v
  have E : of_adj G v u = 1 := by simp [of_adj,edge.symm]
  have keep (z : V) : of_adj (localCompl G u) z u = of_adj G z u := by
    simp only [of_adj,keep_right]
  have mid : of_adj (localCompl G u) u v = 1 := by simp [of_adj,edge]
  unfold pivot
  rw [bit_compl _ _ _ _ xy,bit_compl _ _ _ _ xy,bit_compl _ _ _ _ xu,
    bit_compl _ _ _ _ yu,keep,keep,mid,bit_compl _ _ _ _ xy,
    bit_compl _ _ _ _ xv,bit_compl _ _ _ _ yv,E]
  change _ = of_adj G x y + a*d+b*c
  change of_adj G x y+a*c+(b+a*1)*(d+c*1)+(a+(b+a*1)*1)*(c+(d+c*1)*1)=_
  rcases bit_cases a with h|h <;> rcases bit_cases b with k|k <;>
    rcases bit_cases c with l|l <;> rcases bit_cases d with m|m <;>
    simp only [h,k,l,m,mul_zero,mul_one,add_zero,zero_add,
      show (1:Bit)+1=0 by decide,CharTwo.add_cancel_right]

/-- The retained rectangle after deleting the two pivot vertices. The used row
and column are cleared, which lets later pivots keep their original indices. -/
def schur (A : Matrix I J Bit) (u : I) (v : J) := A+vecMulVec (A.col v) (A u)

@[simp] theorem schur_apply (A : Matrix I J Bit) (u i : I) (v j : J) :
    schur A u v i j = A i j + A i v * A u j := rfl

end
end VertexMinor.Bipartite
