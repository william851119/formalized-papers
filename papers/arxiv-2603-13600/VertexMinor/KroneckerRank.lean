import Mathlib.LinearAlgebra.TensorProduct.Matrix
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.RingTheory.Flat.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions

namespace VertexMinor
open Matrix Module LinearMap
open scoped Kronecker
variable {K I J I' J' : Type*} [Field K] [Fintype I] [Fintype J] [Fintype I'] [Fintype J']

/-- The rank identity for the tensor product of the two coefficient matrices in Claim 3.4. -/
theorem rank_kronecker (A : Matrix I J K) (B : Matrix I' J' K) :
    (A ⊗ₖ B).rank=A.rank*B.rank := by
  classical
  let a := Pi.basisFun K I
  let b := Pi.basisFun K J
  let a' := Pi.basisFun K I'
  let b' := Pi.basisFun K J'
  rw [rank_eq_finrank_range_toLin _ (a.tensorProduct a') (b.tensorProduct b'),
    toLin_kronecker,rank_eq_finrank_range_toLin A a b,rank_eq_finrank_range_toLin B a' b',
    TensorProduct.range_map,← TensorProduct.range_mapIncl,
    LinearMap.finrank_range_of_inj (Module.Flat.tensorProduct_mapIncl_injective_of_right _ _),
    Module.finrank_tensorProduct]

end VertexMinor
