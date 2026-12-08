import VertexMinor.PivotFormula
import VertexMinor.Blocks
import VertexMinor.Gram

namespace VertexMinor.Mixing
open SimpleGraph EvenDegeneracy.Random Matrix Kernel Blocks Finset
open scoped Classical
noncomputable section
variable {U V : Type*} [Fintype U] [DecidableEq U] {r : ℕ}

def finalBits (e : U⊕Fin r ≃ V) (G : SimpleGraph V) : Pair U → Bit :=
  encode ((atVertices G (pivotList (right e))).comap (left e))

omit [Fintype U] [DecidableEq U] in
private theorem bit_at_pair (A : SimpleGraph U) (d : Pair U) :
    encode A d = of_adj A d.val.out.1 d.val.out.2 := by
  have mem : d.val∈A.edgeSet ↔ A.Adj d.val.out.1 d.val.out.2 := by
    conv_lhs => rw [←d.val.out_eq]
    rfl
  simp only [encode,of_adj,mem]

omit [Fintype U] [DecidableEq U] in
/-- Conditioned on both induced graphs, the final edge indicators on U are
the initial indicators translated by the quadratic form in the cross bits. -/
theorem final_assemble (e : U⊕Fin r ≃ V) (A : SimpleGraph U) (B : SimpleGraph (Fin r))
    (X : U×Fin r → Bit) :
    finalBits e (assemble e A B X) = encode A + gramBit (pivotMatrix B) X := by
  let G := assemble e A B X
  funext d
  let a := d.val.out.1
  let b := d.val.out.2
  have ab : a≠b := by
    intro eq
    apply d.prop
    rw [←d.val.out_eq]
    exact eq
  have outside (i : U) (j : Fin r) : left e i≠right e j := by simp [left,right]
  have old : of_adj G (left e a) (left e b)=of_adj A a b := by
    change of_adj (G.comap (left e)) a b=_
    rw [show G.comap (left e)=A from assemble_left ..]
  have rows (i : U) : cross G (left e i) (right e)=fun j => X (i,j) := funext (fun j => assemble_cross ..)
  rw [finalBits,bit_at_pair,Pi.add_apply,bit_at_pair]
  change of_adj (atVertices G (pivotList (right e))) (left e a) (left e b)=_
  rw [pivot_dot G (right e) _ _ ((left e).injective.ne ab) (outside a) (outside b),gram,
    show G.comap (right e)=B from assemble_right ..,rows,rows,old]
  rfl

end
end VertexMinor.Mixing
