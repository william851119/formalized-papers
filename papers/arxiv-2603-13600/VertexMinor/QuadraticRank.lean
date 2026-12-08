import VertexMinor.Quadratic
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Field.ZMod

namespace VertexMinor
open Matrix Module Finset EvenDegeneracy.Random
open scoped Matrix Classical
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]

omit [Fintype I] [DecidableEq I] in
theorem rank_add_bound {J : Type*} [Fintype J] (A B : Matrix I J Bit) : (A+B).rank ≤ A.rank+B.rank := by
  unfold Matrix.rank
  rw [Matrix.mulVecLin_add]
  exact (Submodule.finrank_mono (LinearMap.range_add_le A.mulVecLin B.mulVecLin)).trans
    (Submodule.finrank_add_le_finrank_add_finrank (LinearMap.range A.mulVecLin) (LinearMap.range B.mulVecLin))

/-- The projection that clears the pivot coordinate. -/
def clearDiag (i : I) : Matrix I I Bit := diagonal (fun u=>if u=i then 0 else 1)

def clearMatrix (A : Matrix I I Bit) (i : I) := clearDiag i * A * clearDiag i

theorem clear_apply (A : Matrix I I Bit) (i u v : I) :
    clearMatrix A i u v = if u=i ∨ v=i then 0 else A u v := by
  by_cases h : u=i <;> by_cases k : v=i <;> simp [clearMatrix,clearDiag,mul_diagonal,diagonal_mul,h,k]

theorem rank_clear (A : Matrix I I Bit) (i : I) : A.rank ≤ (clearMatrix A i).rank+2 := by
  let e : I → Bit := Pi.single i 1
  let c (u : I) := if u=i then 0 else A u i
  have eq : A = clearMatrix A i + vecMulVec e (A i) + vecMulVec c e := by
    ext u v
    by_cases h : u=i <;> by_cases k : v=i <;> simp_all [clear_apply,e,c,Pi.single_apply,vecMulVec,Ne.symm]
  have a := rank_add_bound (clearMatrix A i) (vecMulVec e (A i))
  have b := rank_add_bound (clearMatrix A i+vecMulVec e (A i)) (vecMulVec c e)
  have p := rank_vecMulVec_le e (A i)
  have q := rank_vecMulVec_le c e
  rw [←eq] at b
  omega

theorem cleared (i : I) (x : I→Bit) :
    clearDiag i *ᵥ x = Function.update x i 0 := by
  ext j
  by_cases h : j=i <;> simp [clearDiag,mulVec_diagonal,h]

theorem hasPolar_clear {f : (I→Bit)→Bit} {A} (pol : HasPolar f A) (i : I) :
    HasPolar (fun x=>f (Function.update x i 0)) (clearMatrix A i) := by
  intro x y
  simp only [←cleared,Matrix.mulVec_add,Matrix.mulVec_zero]
  rw [pol,clearMatrix,←mulVec_mulVec,←mulVec_mulVec]
  have sym : (clearDiag i)ᵀ=clearDiag i := diagonal_transpose _
  conv_lhs => rw [←vecMul_transpose, sym]
  rw [←dotProduct_mulVec]

omit [DecidableEq I] in
theorem rank_perturb (A : Matrix I I Bit) (a b : I → Bit) :
    A.rank ≤ (A + (vecMulVec a b + vecMulVec b a)).rank+2 := by
  let D := vecMulVec a b + vecMulVec b a
  have h := rank_add_bound (A+D) D
  have eq : A+D+D=A := by apply Matrix.ext; intro u v; exact CharTwo.add_cancel_right (A u v) (D u v)
  rw [eq] at h
  have s := rank_add_bound (vecMulVec a b) (vecMulVec b a)
  have x := rank_vecMulVec_le a b
  have y := rank_vecMulVec_le b a
  dsimp only [D] at h
  omega

end
end VertexMinor
