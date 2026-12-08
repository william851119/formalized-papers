import VertexMinor.Restriction
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

namespace VertexMinor.Kernel
open Matrix SimpleGraph
open scoped Classical
noncomputable section
abbrev F := ZMod 2
variable {V : Type*} {r : ℕ}

def of_adj (G : SimpleGraph V) (x y : V) : F := if G.Adj x y then 1 else 0

theorem bit_symm (G : SimpleGraph V) (x y : V) : of_adj G x y=of_adj G y x := by
  simp only [of_adj,G.adj_comm x y]

theorem bit_compl (G : SimpleGraph V) (v x y : V) (ne : x≠y) :
    of_adj (localCompl G v) x y=of_adj G x y + of_adj G x v * of_adj G y v := by
  simp only [of_adj,localCompl_adj _ ne,G.adj_comm x v,G.adj_comm y v]
  by_cases a : G.Adj x y <;> by_cases b : G.Adj v x <;> by_cases c : G.Adj v y <;>
    simp [a,b,c]
  decide

def tailGraph (B : SimpleGraph (Fin (r+1))) : SimpleGraph (Fin r) :=
  (localCompl B 0).comap Fin.succ

def step (B : SimpleGraph (Fin (r+1))) :
    (F × (Fin r → F)) ≃ₗ[F] (F × (Fin r → F)) :=
  (LinearEquiv.refl F F).skewProd (LinearEquiv.refl F _)
    (LinearMap.id.smulRight fun j => of_adj B j.succ 0)

/-- The invertible triangular change from initial cross-edges to the
incidences at the successive complementation times. -/
def transform : {r : ℕ} → (B : SimpleGraph (Fin r)) → (Fin r → F) ≃ₗ[F] (Fin r → F)
  | 0,_ => LinearEquiv.refl F _
  | r+1,B =>
    let split := (Fin.consLinearEquiv F (fun _ : Fin (r+1) => F)).symm
    split.trans ((step B).trans (((LinearEquiv.refl F F).prodCongr
      (transform (tailGraph B))).trans split.symm))

theorem transform_zero (B : SimpleGraph (Fin (r+1))) (x : Fin (r+1) → F) :
    transform B x 0=x 0 := rfl

theorem transform_succ (B : SimpleGraph (Fin (r+1))) (x : Fin (r+1) → F) (j : Fin r) :
    transform B x j.succ=transform (tailGraph B)
      (fun k => x k.succ + x 0 * of_adj B k.succ 0) j := rfl

def pivotMatrix (B : SimpleGraph (Fin r)) : Matrix (Fin r) (Fin r) F :=
  let T := (transform B).toLinearMap.toMatrix'
  Tᵀ*T

theorem pivotMatrix_symm (B : SimpleGraph (Fin r)) : (pivotMatrix B).IsSymm := by
  unfold pivotMatrix
  exact Matrix.isSymm_transpose_mul_self _

theorem pivotMatrix_unit (B : SimpleGraph (Fin r)) : IsUnit (pivotMatrix B) := by
  let T := (transform B).toLinearMap.toMatrix'
  have h : IsUnit T := by
    apply (Matrix.mulVec_injective_iff_isUnit ..).mp
    intro x y eq
    exact (transform B).injective (by simpa [T] using eq)
  exact ((Matrix.isUnit_transpose ..).mpr h).mul h

theorem gram (B : SimpleGraph (Fin r)) (x y : Fin r → F) :
    transform B x ⬝ᵥ transform B y=x ⬝ᵥ (pivotMatrix B *ᵥ y) := by
  let T := (transform B).toLinearMap.toMatrix'
  change _=x ⬝ᵥ ((Tᵀ*T) *ᵥ y)
  rw [←Matrix.mulVec_mulVec,Matrix.dotProduct_transpose_mulVec,dotProduct_comm]
  simp [T,LinearMap.toMatrix'_mulVec]

end
end VertexMinor.Kernel
