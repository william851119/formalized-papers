import GraphPolyNormal.SplitSpectrum
import GraphPolyNormal.ProductMoments
import GraphPolyNormal.Signs

namespace GraphPolyNormal.Split
open Finset Matrix Polynomial SimpleGraph
open scoped Classical
noncomputable section

def row (a b : ℕ) : ℝ[X] := unsignedRow ((graph a b).lapMatrix ℝ).charpoly

theorem row_product (a b : ℕ) : row a b=∏z:Vertex a b,(X+C (eigenvalue z)) := by
  rw [row,unsignedRow,Matrix.charpoly_natDegree_eq_dim,split_charpoly,Polynomial.prod_comp]
  simp only [sub_comp,X_comp,C_comp]
  simp_rw [show ∀i : Vertex a b,(-X-C (eigenvalue i):ℝ[X])= -(X+C (eigenvalue i)) by intro _; ring]
  rw [prod_neg]
  simp only [card_univ,←mul_assoc,map_pow,map_neg,map_one]
  rw [←mul_pow]; simp

theorem row_explicit (a b : ℕ) : row a b =
    X*(X+C ((b:ℝ)+1))^a*(X+C ((a:ℝ)+b+2))^(b+1) := by
  rw [row_product,Fintype.prod_sum_type,Fintype.prod_option]
  simp [eigenvalue]

theorem variance_exact (a b : ℕ) : variance (row a b)=
    (a:ℝ)*((b:ℝ)+1)/((b:ℝ)+2)^2+
      ((b:ℝ)+1)*((a:ℝ)+b+2)/((a:ℝ)+b+3)^2 := by
  have pos (z : Vertex a b) : 0≤eigenvalue z := by rcases z with (_|i)|j <;> simp [eigenvalue] <;> positivity
  rw [coeff_variance_product (c:=1) eigenvalue zero_lt_one pos (by simpa using row_product a b),
    Fintype.sum_sum_type,Fintype.sum_option]
  simp [eigenvalue,bernoulliVar]
  field_simp
  ring

theorem complete (b : ℕ) : graph 0 b = ⊤ := by
  ext x y
  rcases x with (_|i)|k <;> rcases y with (_|j)|l <;> simp [graph] <;> first | exact Fin.elim0 i | exact Fin.elim0 j

theorem complete_row (b : ℕ) : row 0 b=X*(X+C ((b:ℝ)+2))^(b+1) := by
  simp [row_explicit]

end
end GraphPolyNormal.Split
