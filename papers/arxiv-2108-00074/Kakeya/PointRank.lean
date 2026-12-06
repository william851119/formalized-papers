import Kakeya.PointConditions
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

namespace Kakeya
open MvPolynomial
noncomputable section
variable {F : Type*} [Field F] {n : ℕ}

/-- The low Taylor coefficients are shared by every line through the point.
The high coefficients are indexed separately for each chosen direction. -/
def pointData (q r R : ℕ) (p : Fin (n+1) → F) (B : Finset (Fin n → F)) :
    Poly (Fin (n+1)) F →ₗ[F]
      ((↥(boundedExponents (n+1) (R-1)) → F) × ((↥B × ↥(highIndices n q r R)) → F)) :=
  (LinearMap.pi fun a ↦ (aeval p).toLinearMap.comp (hasse a.val)).prod
    (LinearMap.pi fun e ↦ lineCoefficient p e.1.val e.2.val.1 e.2.val.2)

theorem pointData_conditions {q r R : ℕ} {p : Fin (n+1) → F} {B : Finset (Fin n → F)}
    (hr : 0<r) (hR : r≤R) (f : Poly (Fin (n+1)) F) (zero : pointData q r R p B f=0)
    (b : Fin n → F) (hb : b∈B) (i : Exponent n) (hi : i.degree<r) (j : ℕ) (hj : j<R-i.degree/q) :
    lineCoefficient p b i j f = 0 := by
  have van : Vanishes R p f := by
    intro a ha
    have idx : a ∈ boundedExponents (n+1) (R-1) := mem_boundedExponents.mpr (by omega)
    exact congrFun (congrArg Prod.fst zero) ⟨a,idx⟩
  by_cases low : i.degree+j<R
  · exact low_lineCoefficient p b i j R low f van
  · have high : (i,j) ∈ highIndices n q r R := (mem_highIndices hr hR).mpr ⟨hi,hj,by omega⟩
    exact congrFun (congrArg Prod.snd zero) (⟨b,hb⟩,⟨(i,j),high⟩)

theorem pointData_vanishes {q r R : ℕ} {p : Fin (n+1) → F} {B : Finset (Fin n → F)}
    (hr : 0<r) (hR : r≤R) (f : Poly (Fin (n+1)) F) (zero : pointData q r R p B f=0)
    (b : Fin n → F) (hb : b∈B) (a : Fin (n+1) → F) (t : F) (hp : linePoint a (Fin.cons 1 b) t=p) :
    VanishesAlong q r R a b t f := by
  rw [vanishesAlong_iff,hp]
  exact pointData_conditions hr hR f zero b hb

/-- The simultaneous line conditions defining W_p in Lemma 10. -/
def pointSpace (q r R : ℕ) (p : Fin (n+1) → F) (B : Finset (Fin n → F)) :
    Submodule F (Poly (Fin (n+1)) F) :=
  ⨅ (b : ↥B) (i : Exponent n) (_ : i.degree<r) (j : ℕ) (_ : j<R-i.degree/q), (lineCoefficient p b.val i j).ker

theorem mem_pointSpace (q r R : ℕ) (p : Fin (n+1) → F) (B : Finset (Fin n → F)) (f : Poly (Fin (n+1)) F) :
    f ∈ pointSpace q r R p B ↔ ∀ b ∈ B, ∀ i : Exponent n, i.degree<r → ∀ j < R-i.degree/q,
      lineCoefficient p b i j f = 0 := by
  simp [pointSpace,Submodule.mem_iInf,LinearMap.mem_ker]

/-- Finite, unrounded rank bound before the asymptotic computation in Lemma 10. -/
theorem point_codimension {q r R : ℕ} (hr : 0<r) (hR : r≤R) (p : Fin (n+1) → F) (B : Finset (Fin n → F)) :
    Module.finrank F (Poly (Fin (n+1)) F ⧸ pointSpace q r R p B) ≤
      (R+n).choose (n+1) + B.card*(highIndices n q r R).card := by
  let L := pointData q r R p B
  have sub : L.ker ≤ pointSpace q r R p B := by
    intro f hf
    exact (mem_pointSpace ..).mpr (pointData_conditions hr hR f hf)
  haveI : Module.Finite F (Poly (Fin (n+1)) F ⧸ L.ker) := Module.Finite.equiv L.quotKerEquivRange.symm
  have le := LinearMap.finrank_range_le (Submodule.factor sub)
  rw [LinearMap.range_eq_top.mpr (Submodule.factor_surjective sub),finrank_top] at le
  apply le.trans
  rw [L.quotKerEquivRange.finrank_eq]
  apply (Submodule.finrank_le L.range).trans_eq
  simp [Module.finrank_prod,card_boundedExponents,show R-1+(n+1)=R+n by omega]

end
end Kakeya
