import Kakeya.ConstraintDegrees
import Mathlib.LinearAlgebra.Basis.VectorSpace

namespace Kakeya
open MvPolynomial
open scoped Classical
noncomputable section
variable {n : ℕ} {F : Type*} [Field F]

def lowIndices (n q r R : ℕ) : Finset (Exponent n × ℕ) :=
  (boundedExponents n (r-1) ×ˢ Finset.range R).filter
    (fun e ↦ e.2<R-e.1.degree/q ∧ e.1.degree+e.2<R)

theorem mem_lowIndices {q r R : ℕ} (hr : 0<r) (i : Exponent n) (j : ℕ) :
    (i,j) ∈ lowIndices n q r R ↔ i.degree<r ∧ j<R-i.degree/q ∧ i.degree+j<R := by
  rw [lowIndices,Finset.mem_filter,Finset.mem_product]
  change (i ∈ boundedExponents n (r-1) ∧ j ∈ Finset.range R) ∧
    j<R-i.degree/q ∧ i.degree+j<R ↔ _
  rw [mem_boundedExponents,Finset.mem_range]
  omega

def conditions (p : Fin (n+1) → F) (B : Finset (Fin n → F)) (S : Finset (Exponent n × ℕ)) :
    Poly (Fin (n+1)) F →ₗ[F] ((↥B × ↥S) → F) :=
  LinearMap.pi fun e ↦ lineCoefficient p e.1.val e.2.val.1 e.2.val.2

private def truncation (R : ℕ) (p : Fin (n+1) → F) (f : Poly (Fin (n+1)) F) :
    Poly (Fin (n+1)) F :=
  (shift p).symm (∑ k ∈ Finset.range R, homogeneousComponent k (shift p f))

private theorem truncation_eval (R : ℕ) (p : Fin (n+1) → F) (f : Poly (Fin (n+1)) F)
    (b : Fin n → F) (i : Exponent n) (j : ℕ) :
    lineCoefficient p b i j (truncation R p f) =
      if i.degree+j<R then lineCoefficient p b i j f else 0 := by
  rw [lineCoefficient_component,lineCoefficient_component]
  simp only [truncation,AlgEquiv.apply_symm_apply,map_sum]
  simp_rw [homogeneousComponent_of_mem (homogeneousComponent_isHomogeneous _ _)]
  by_cases h : i.degree+j<R <;> simp [apply_ite,h]

theorem condition_split_ker {q r R : ℕ} (hr : 0<r) (hR : r≤R)
    (p : Fin (n+1) → F) (B : Finset (Fin n → F)) :
    pointSpace q r R p B = (conditions p B (lowIndices n q r R)).ker ⊓
      (conditions p B (highIndices n q r R)).ker := by
  ext f
  rw [mem_pointSpace,Submodule.mem_inf,LinearMap.mem_ker,LinearMap.mem_ker]
  constructor
  · intro h
    constructor
    · funext e
      obtain ⟨hi,hj,_⟩ := (mem_lowIndices hr ..).mp e.2.property
      exact h _ e.1.property _ hi _ hj
    · funext e
      obtain ⟨hi,hj,_⟩ := (mem_highIndices hr hR).mp e.2.property
      exact h _ e.1.property _ hi _ hj
  · rintro ⟨lo,hi⟩ b hb i ir j jr
    by_cases small : i.degree+j<R
    · exact congrFun lo (⟨b,hb⟩,⟨(i,j),(mem_lowIndices hr ..).mpr ⟨ir,jr,small⟩⟩)
    · exact congrFun hi (⟨b,hb⟩,⟨(i,j),(mem_highIndices hr hR).mpr ⟨ir,jr,by omega⟩⟩)

/-- Equation (3) in the proof of Lemma 10. The degree cut separates the two
families of linear constraints exactly. -/
theorem point_codimension_split {q r R : ℕ} (hr : 0<r) (hR : r≤R)
    (p : Fin (n+1) → F) (B : Finset (Fin n → F)) :
    Module.finrank F (Poly (Fin (n+1)) F ⧸ pointSpace q r R p B) =
      Module.finrank F (Poly (Fin (n+1)) F ⧸ (conditions p B (lowIndices n q r R)).ker) +
      Module.finrank F (Poly (Fin (n+1)) F ⧸ (conditions p B (highIndices n q r R)).ker) := by
  let L := conditions p B (lowIndices n q r R)
  let H := conditions p B (highIndices n q r R)
  have split : L.ker ⊔ H.ker = ⊤ := by
    apply top_unique
    intro f _
    let t := truncation R p f
    refine Submodule.mem_sup.mpr ⟨f-t,?_,t,?_,sub_add_cancel ..⟩
    · apply LinearMap.mem_ker.mpr
      funext e
      have small := ((mem_lowIndices hr ..).mp e.2.property).2.2
      change lineCoefficient _ _ _ _ (f-t) = 0
      rw [map_sub,show lineCoefficient _ _ _ _ t = _ from truncation_eval ..,if_pos small,sub_self]
    · apply LinearMap.mem_ker.mpr
      funext e
      have large := ((mem_highIndices hr hR).mp e.2.property).2.2
      exact (truncation_eval ..).trans (if_neg (not_lt_of_ge large))
  rw [condition_split_ker hr hR]
  change Module.finrank F (_ ⧸ (L.ker ⊓ H.ker)) = Module.finrank F (_ ⧸ L.ker) + Module.finrank F (_ ⧸ H.ker)
  rw [← LinearMap.ker_prod,(L.prod H).quotKerEquivRange.finrank_eq,L.quotKerEquivRange.finrank_eq,
    H.quotKerEquivRange.finrank_eq,LinearMap.range_prod_eq split]
  let e : L.range.prod H.range ≃ₗ[F] (L.range × H.range) :=
    { toFun := fun x ↦ (⟨x.val.1,x.property.1⟩,⟨x.val.2,x.property.2⟩)
      invFun := fun x ↦ ⟨(x.1.val,x.2.val),x.1.property,x.2.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  rw [e.finrank_eq,Module.finrank_prod]

end
end Kakeya
