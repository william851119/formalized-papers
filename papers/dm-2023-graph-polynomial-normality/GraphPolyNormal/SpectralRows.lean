import GraphPolyNormal.SignlessKernel
import GraphPolyNormal.Signs

namespace GraphPolyNormal.Graphs
open Finset Matrix Polynomial SimpleGraph
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem spectral_factors (A : Matrix V V ℝ) (h : A.IsHermitian) :
    unsignedRow A.charpoly=∏i,(X+C (h.eigenvalues i)) := by
  rw [unsignedRow,Matrix.charpoly_natDegree_eq_dim,h.charpoly_eq]
  rw [Polynomial.prod_comp]
  simp only [RCLike.ofReal_real_eq_id,id_eq]
  simp only [sub_comp,X_comp,C_comp]
  simp_rw [show ∀ i : V, (-X-C (h.eigenvalues i) : ℝ[X])= -(X+C (h.eigenvalues i)) by intro i; ring]
  rw [prod_neg]
  simp only [card_univ,←mul_assoc,map_pow,map_neg,map_one]
  rw [←mul_pow]; simp

omit [Fintype V] in
private theorem coeff_pos_product (b : V→ℝ) (hb : ∀i,0≤b i) (S : Finset V) (j : ℕ) :
    0≤(∏i∈S,(X+C (b i):ℝ[X])).coeff j := by
  induction S using Finset.induction_on generalizing j with
  | empty => simp [coeff_one]; split <;> norm_num
  | @insert a S ha ih =>
    rw [prod_insert ha,add_mul,coeff_add,mul_comm X,coeff_C_mul]
    exact add_nonneg (by cases j with
      | zero => simp
      | succ j => simpa using ih j) (mul_nonneg (hb a) (ih j))

theorem natural_spectral (Z : Matrix V V ℤ) (A : Matrix V V ℝ) (integral : Z.map (Int.castRingHom ℝ)=A)
    (pos : A.PosSemidef) (j : ℕ) : ∃a:ℕ,(unsignedRow A.charpoly).coeff j=a := by
  have nonneg : 0≤(unsignedRow A.charpoly).coeff j := by
    rw [spectral_factors A pos.isHermitian]
    exact coeff_pos_product _ pos.eigenvalues_nonneg _ _
  let z := (-1:ℤ)^(A.charpoly.natDegree+j)*Z.charpoly.coeff j
  have eq : (unsignedRow A.charpoly).coeff j=(z:ℝ) := by
    rw [unsignedRow_coeff]
    simp only [z,Int.cast_mul,Int.cast_pow,Int.cast_neg,Int.cast_one]
    rw [←integral,Matrix.charpoly_map,coeff_map]; rfl
  use z.toNat
  rw [eq]; exact_mod_cast (Int.toNat_of_nonneg (by exact_mod_cast (eq ▸ nonneg : 0≤(z:ℝ)))).symm

theorem spectral_next (A : Matrix V V ℝ) (h : A.IsHermitian) :
    (unsignedRow A.charpoly).nextCoeff=A.trace := by
  rw [spectral_factors A h,h.trace_eq_sum_eigenvalues]
  simpa only [RCLike.ofReal_real_eq_id,id_eq,map_neg,sub_neg_eq_add,sum_neg_distrib,neg_neg] using
    (prod_X_sub_C_nextCoeff (s:=univ) (fun i=> -h.eigenvalues i))

end
end GraphPolyNormal.Graphs
