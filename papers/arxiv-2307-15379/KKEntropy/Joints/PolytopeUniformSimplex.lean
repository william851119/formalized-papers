import KKEntropy.Joints.Polytope
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

namespace KKEntropy.Joints.UniformVolume
open Finset Matrix Set
noncomputable section
variable {d : ℕ}

/-- The j-th column is the j-th nonzero vertex of the ordered chamber. -/
def vertices (c : Fin d→ℝ) : Matrix (Fin d) (Fin d) ℝ := fun i j => if i≤j then c j else 0

def simplex (d : ℕ) : Set (Fin d→ℝ) := {y | (∀j,0≤y j) ∧ ∑j,y j≤1}

theorem vertices_det (c : Fin d→ℝ) : (vertices c).det=∏j,c j := by
  rw [det_of_upperTriangular (show (vertices c).BlockTriangular id from fun i j h => by
    have h' : j < i := h
    exact if_neg (not_le.mpr h'))]
  simp [vertices]

theorem vertex_row (c y : Fin d→ℝ) (i : Fin d) :
    (vertices c).toLin' y i = ∑j,if i≤j then c j*y j else 0 := by
  simp [toLin'_apply,mulVec,dotProduct,vertices,ite_mul]

theorem column_height (c y : Fin d→ℝ) :
    ∑i,(vertices c).toLin' y i = ∑j,((j.val:ℝ)+1)*(c j*y j) := by
  simp only [vertex_row]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [←sum_filter]
  have shape : univ.filter (fun i : Fin d => i≤j)=Finset.Iic j := by ext; simp
  simp [shape,Fin.card_Iic]

theorem vertex_antitone (c y : Fin d→ℝ) (hp : ∀j,0≤c j*y j) :
    Antitone ((vertices c).toLin' y) := by
  intro i j hij
  simp only [vertex_row]
  apply sum_le_sum
  intro k _
  by_cases hk : j≤k
  · simp [hk,hij.trans hk]
  · simp [hk]; split <;> simp [hp]

/-- Conversely, successive coordinate differences are precisely the positive
column heights times the barycentric coefficients. -/
theorem nonneg_of_vertex_antitone (c y : Fin d→ℝ) (hc : ∀i,0<c i)
    (hp : ∀i,0≤(vertices c).toLin' y i) (anti : Antitone ((vertices c).toLin' y)) :
    ∀i,0≤y i := by
  intro i
  let tail := ∑j,if i<j then c j*y j else 0
  have split : (vertices c).toLin' y i=c i*y i+tail := by
    rw [vertex_row]
    calc
      _ = ∑j, ((if j=i then c j*y j else 0)+(if i<j then c j*y j else 0)) := by
        apply sum_congr rfl; intro j _; split_ifs <;> grind
      _ = _ := by simp [sum_add_distrib,tail]
  have ht : tail≤(vertices c).toLin' y i := by
    by_cases h : i.val+1<d
    · let next : Fin d := ⟨i.val+1,h⟩
      have he : tail=(vertices c).toLin' y next := by
        rw [vertex_row]
        apply sum_congr rfl
        intro j _
        have iff : i<j ↔ next≤j := by change i.val<j.val ↔ i.val+1≤j.val; omega
        simp only [iff]
      exact he.trans_le (anti (show i≤next from Nat.le_succ i.val))
    · have hx (j : Fin d) : ¬i<j := by change ¬i.val<j.val; omega
      simpa [tail,hx] using hp i
  exact nonneg_of_mul_nonneg_right (by linarith only [split,ht] : 0≤c i*y i) (hc i)

/-- The simplex cut out by `u ∑ xᵢ + v max xᵢ ≤ 1` has vertices
of heights `(u(j+1)+v)⁻¹`. -/
theorem ordered_simplex_image {n : ℕ} (u v : ℝ) (hv : 0≤v)
    (hc : ∀j : Fin (n+1),0<u*((j.val:ℝ)+1)+v) :
    let c (j : Fin (n+1)) := (u*((j.val:ℝ)+1)+v)⁻¹
    (vertices c).toLin' '' simplex (n+1) =
      {x | ((∀i,0≤x i) ∧ ∀i,u*(∑j,x j)+v*x i≤1) ∧ Antitone x} := by
  classical
  intro c
  have pos (j) : 0<c j := inv_pos.mpr (hc j)
  have linear (y : Fin (n+1)→ℝ) :
      u*(∑i,(vertices c).toLin' y i)+v*((vertices c).toLin' y 0)=∑i,y i := by
    rw [column_height,vertex_row]
    simp only [Fin.zero_le,if_true,mul_sum,←sum_add_distrib]
    apply sum_congr rfl
    intro j _
    dsimp [c]
    field_simp [(hc j).ne']
  ext x
  constructor
  · rintro ⟨y,⟨yp,ys⟩,rfl⟩
    have products (j) := mul_nonneg (pos j).le (yp j)
    have anti := vertex_antitone c y products
    refine ⟨⟨fun i => ?_,fun i => ?_⟩,anti⟩
    · rw [vertex_row]; exact sum_nonneg fun k _ => by split <;> simp [products]
    · exact (add_le_add_right (mul_le_mul_of_nonneg_left (anti (Fin.zero_le i)) hv) _).trans
        ((linear y).trans_le ys)
  · rintro ⟨⟨xp,bound⟩,anti⟩
    have det : LinearMap.det (vertices c).toLin' ≠ 0 := by
      rw [LinearMap.det_toLin',vertices_det]
      exact (prod_pos fun j _ => pos j).ne'
    obtain ⟨y,rfl⟩ := ((vertices c).toLin'.equivOfDetNeZero det).surjective x
    refine ⟨y,⟨nonneg_of_vertex_antitone c y pos xp anti,?_⟩,rfl⟩
    rw [←linear]
    exact bound 0

end
end KKEntropy.Joints.UniformVolume
