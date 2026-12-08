import VertexMinor.BipartitePaths
import VertexMinor.PivotTransform

namespace VertexMinor.Bipartite
set_option backward.isDefEq.respectTransparency false
open Finset Matrix EvenDegeneracy.Random
open scoped Classical Matrix
noncomputable section
abbrev Sq (n : ℕ) := Matrix (Fin n) (Fin n) Bit

def tailBlock {r : ℕ} (B : Sq (r+1)) : Sq r := (schur B 0 0).submatrix Fin.succ Fin.succ

private def shear {r : ℕ} (v : Fin r→Bit) :
    (Bit × (Fin r → Bit)) ≃ₗ[Bit] (Bit × (Fin r → Bit)) :=
  (LinearEquiv.refl Bit Bit).skewProd (LinearEquiv.refl Bit _) (LinearMap.id.smulRight v)

/-- Current incidences in their order of use, computed from the original cross-edge vector. -/
def triangular (row : Bool) : {r : ℕ} → Sq r → (Fin r → Bit) ≃ₗ[Bit] (Fin r → Bit)
  | 0,_ => LinearEquiv.refl _ _
  | r+1,B =>
    let split := (Fin.consLinearEquiv Bit (fun _ : Fin (r+1) => Bit)).symm
    let v := fun j : Fin r=>if row then B 0 j.succ else B j.succ 0
    split.trans ((shear v).trans (((LinearEquiv.refl Bit Bit).prodCongr
      (triangular row (tailBlock B))).trans split.symm))

@[simp] theorem triangular_zero {r} (row : Bool) (B : Sq (r+1)) (x : Fin (r+1)→Bit) :
    triangular row B x 0=x 0 := rfl

theorem triangular_succ {r} (row : Bool) (B : Sq (r+1)) (x : Fin (r+1)→Bit) (j : Fin r) :
    triangular row B x j.succ=triangular row (tailBlock B)
      (fun k=>x k.succ+x 0*(if row then B 0 k.succ else B k.succ 0)) j := rfl

def kernel {r} (B : Sq r) : Sq r :=
  (triangular true B).toLinearMap.toMatrix'ᵀ * (triangular false B).toLinearMap.toMatrix'

theorem kernel_unit {r} (B : Sq r) : IsUnit (kernel B) := by
  have unit (row : Bool) : IsUnit (triangular row B).toLinearMap.toMatrix' := by
    apply (Matrix.mulVec_injective_iff_isUnit ..).mp
    intro x y h
    exact (triangular row B).injective (by simpa using h)
  exact ((Matrix.isUnit_transpose ..).mpr (unit true)).mul (unit false)

theorem kernel_dot {r} (B : Sq r) (x y : Fin r→Bit) :
    triangular true B x ⬝ᵥ triangular false B y = x ⬝ᵥ (kernel B *ᵥ y) := by
  unfold kernel
  rw [←mulVec_mulVec,dotProduct_transpose_mulVec,dotProduct_comm]
  simp [LinearMap.toMatrix'_mulVec]

/-- Every retained cross-edge is shifted by the bilinear form for the actual successful order. -/
theorem after_dot {I J : Type*} {r} (A : Matrix I J Bit) (u : Fin r→I) (v : Fin r→J) (x : I) (y : J) :
    after A (List.ofFn (fun i=>(u i,v i))) x y =
      A x y + (fun i=>A x (v i)) ⬝ᵥ (kernel (A.submatrix u v) *ᵥ fun i=>A (u i) y) := by
  rw [←kernel_dot]
  induction r generalizing A with
  | zero => simp [after,dotProduct]
  | succ r ih =>
    rw [List.ofFn_succ]
    change after (schur A (u 0) (v 0)) (List.ofFn (fun j : Fin r=>(u j.succ,v j.succ))) x y=_
    rw [ih _ (fun j=>u j.succ) (fun j=>v j.succ)]
    conv_rhs => rw [dotProduct,Fin.sum_univ_succ]
    rw [dotProduct]
    simp only [triangular_zero,triangular_succ,if_true,if_false,Bool.false_eq_true,submatrix_apply,schur_apply]
    have h : (schur A (u 0) (v 0)).submatrix (fun j=>u j.succ) (fun j=>v j.succ) =
        tailBlock (A.submatrix u v) := rfl
    rw [h]
    simp only [←add_assoc]
    simp only [mul_comm (A (u 0) y)]

end
end VertexMinor.Bipartite
