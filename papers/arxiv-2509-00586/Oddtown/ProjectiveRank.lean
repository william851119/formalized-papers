import Oddtown.Projective
import Oddtown.ProjectiveFactor
import Mathlib.RingTheory.Norm.Basic
import Mathlib.FieldTheory.Finite.GaloisField

namespace Oddtown.Projective
open Matrix Finset Module
open scoped Classical
noncomputable section

variable {p e a s : ℕ} [Fact p.Prime]

private theorem expand_coords {K : Type*} [Field K] [Algebra (ZMod p) K]
    (b : Basis (Fin e) (ZMod p) K) (x y : Fin s→K) (i j : Fin e) :
    (Algebra.leftMulMatrix b (x ⬝ᵥ y)) i j =
    ∑ h : Fin s × Fin e, b.repr (x h.1) h.2 * (Algebra.leftMulMatrix b (b h.2*y h.1)) i j := by
  simp only [dotProduct,map_sum,Matrix.sum_apply,Fintype.sum_prod_type]
  refine sum_congr rfl fun t _ => ?_
  have expand : x t*y t = ∑ u, b.repr (x t) u • (b u*y t) := by
    calc _ = (∑ u, b.repr (x t) u • b u)*y t := by rw [b.sum_repr]
         _ = _ := by rw [Finset.sum_mul]; simp only [smul_mul_assoc]
  rw [expand,map_sum,Matrix.sum_apply]
  simp [map_smul]

/-- Proposition 2.4. The norm determinant lifts to the prime-power ring,
and Euler's power converts it into the binary complement-incidence matrix.
The row factors use ordered coordinate monomials in the chosen basis. -/
theorem rank_from_basis {K : Type*} [Field K] [Fintype K] [Algebra (ZMod p) K]
    (b : Basis (Fin e) (ZMod p) K) (ha : 0<a) :
    innerRank (matrix (ZMod (p^a)) K s) ≤ (s*e)^(e*(p^a).totient) := by
  let R := ZMod (p^a)
  let red : R →+* ZMod p := ZMod.castHom (dvd_pow_self p ha.ne') _
  let lift (z : ZMod p) : R := (z.val : ℕ)
  have reduces (z : ZMod p) : red (lift z)=z := by
    change red (z.val : ZMod (p^a))=z
    rw [map_natCast,ZMod.natCast_zmod_val]
  let X (x : Point K s) (h : Fin s × Fin e) : R := lift (b.repr (x.rep h.1) h.2)
  let Y (y : Point K s) (i : Fin e) (h : Fin s × Fin e) (j : Fin e) : R :=
    lift ((Algebra.leftMulMatrix b (b h.2*y.rep h.1)) i j)
  let L (x y : Point K s) : Matrix (Fin e) (Fin e) R := fun i => ∑ h, X x h • Y y i h
  have lifted (x y : Point K s) : (L x y).map red = Algebra.leftMulMatrix b (x.rep ⬝ᵥ y.rep) := by
    ext i j
    rw [expand_coords]
    simp only [Matrix.map_apply,L,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,map_sum,map_mul,
      X,Y,reduces]
  have norm (x y : Point K s) : red (L x y).det=Algebra.norm (ZMod p) (x.rep ⬝ᵥ y.rep) := by
    rw [Algebra.norm_eq_matrix_det b,red.map_det]
    exact congrArg Matrix.det (lifted x y)
  have eq : matrix R K s = fun x y => (L x y).det^(p^a).totient := by
    ext x y
    rw [power_indicator (Fact.out : p.Prime) ha _ red,norm]
    simp only [Algebra.norm_eq_zero_iff_of_basis b,matrix,mem_support,ite_not]
  apply factorsThrough_iff.mp
  rw [eq]
  simpa only [Fintype.card_prod,Fintype.card_fin] using
    factored_det_power (p^a).totient X Y

noncomputable instance instGaloisFintype (p e : ℕ) [Fact p.Prime] : Fintype (GaloisField p e) :=
  Fintype.ofFinite _

theorem proposition2_4 (p e a : ℕ) [Fact p.Prime] (he : 0<e) (ha : 0<a) :
    ∃ C₀ : ℕ, ∀ s ≥ 2, innerRank (matrix (ZMod (p^a)) (GaloisField p e) s)
      ≤ C₀*s^(e*(p^a).totient) := by
  let b := Module.finBasisOfFinrankEq (ZMod p) (GaloisField p e) (GaloisField.finrank p he.ne')
  refine ⟨e^(e*(p^a).totient),fun s _ => ?_⟩
  simpa [mul_pow,Nat.mul_comm] using rank_from_basis (s:=s) b ha

end
end Oddtown.Projective
