import GraphPolyNormal.SplitLaplacian
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

namespace GraphPolyNormal.Split
open Finset Matrix Polynomial SimpleGraph
open scoped Classical
noncomputable section

variable {a b : ℕ}

def eigenvalue : Vertex a b→ℝ
  | .inl none => 0
  | .inl (some _) => b+1
  | .inr _ => (a:ℝ)+b+2

def mode : Vertex a b→Vertex a b→ℝ
  | .inl none, _ => 1
  | .inl (some i), .inl j => (if some i=j then 1 else 0)-(if j=none then 1 else 0)
  | .inl (some _), .inr _ => 0
  | .inr _, .inl _ => -1
  | .inr j, .inr k => if j=k then a+1 else 0

private theorem mode_sum (z : Vertex a b) :
    ∑v,mode z v = if z=.inl none then (a:ℝ)+b+2 else 0 := by
  rcases z with (_|i)|j <;>
    simp [Fintype.sum_sum_type,mode]
  ring

theorem lap_mode (z : Vertex a b) :
    (graph a b).lapMatrix ℝ *ᵥ mode z = eigenvalue z • mode z := by
  ext v
  cases v with
  | inl x =>
    rw [lap_left,Pi.smul_apply,smul_eq_mul]
    rcases z with (_|i)|j <;> simp [mode,eigenvalue]
    ring
  | inr j =>
    rw [lap_right,Pi.smul_apply,smul_eq_mul,mode_sum]
    rcases z with (_|i)|k <;> simp [mode,eigenvalue]

private theorem independent (a b : ℕ) : LinearIndependent ℝ (mode (a:=a) (b:=b)) := by
  rw [Fintype.linearIndependent_iff]
  intro c zero z
  have val (v : Vertex a b) : ∑j,c j*mode j v=0 := by
    simpa [Finset.sum_apply] using congrFun zero v
  have total : ∑j,c j*(∑v,mode j v)=0 := by
    simp_rw [mul_sum]
    rw [sum_comm]
    simp [val]
  simp_rw [mode_sum,mul_ite,mul_zero] at total
  simp at total
  have value : c (.inl none)=0 := total.resolve_right (by positivity)
  have right (j : Fin (b+1)) : c (.inr j)=0 := by
    have e := val (.inr j)
    simp [Fintype.sum_sum_type,Fintype.sum_option,mode,value,mul_ite] at e
    exact e.resolve_right (by positivity)
  rcases z with (_|i)|j
  · exact value
  · have e := val (.inl (some i))
    simpa [Fintype.sum_sum_type,Fintype.sum_option,mode,value,right,mul_ite] using e
  · exact right j

theorem split_charpoly (a b : ℕ) :
    ((graph a b).lapMatrix ℝ).charpoly=∏z:Vertex a b,(X-C (eigenvalue z):ℝ[X]) := by
  let B := basisOfPiSpaceOfLinearIndependent (independent a b)
  have basis (i : Vertex a b) : B i=mode i := by
    exact congrFun (coe_basisOfPiSpaceOfLinearIndependent (independent a b)) i
  let M := (graph a b).lapMatrix ℝ
  have diagonal : LinearMap.toMatrix B B M.toLin' = Matrix.diagonal eigenvalue := by
    ext i j
    rw [LinearMap.toMatrix_apply,basis,Matrix.toLin'_apply,lap_mode,←basis,map_smul]
    by_cases eq : i=j <;> simp [Matrix.diagonal,eq]
  rw [←Matrix.charpoly_toLin',←LinearMap.charpoly_toMatrix M.toLin' B,diagonal,charpoly_diagonal]

end
end GraphPolyNormal.Split
