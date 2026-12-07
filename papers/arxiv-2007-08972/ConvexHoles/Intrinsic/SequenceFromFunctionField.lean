import ConvexHoles.RiemannJets
import RiemannRoch.CoordinateFree.RiemannRoch
namespace ConvexHoles
open FunctionField Module
open scoped Polynomial RatFunc WithZero
noncomputable section

variable {K : Type*} [Field K] [Algebra BitField K]
  [Algebra BitField[X] K] [Algebra BitField⟮X⟯ K]
  [IsScalarTower BitField BitField[X] K] [IsScalarTower BitField[X] BitField⟮X⟯ K]
  [FunctionField BitField K] [Algebra.IsSeparable BitField⟮X⟯ K]
  [FunctionField.IsFullConstantField BitField K]

private theorem space_eq (D : FunctionField.Divisor BitField K) :
    divisorSpace (fun p : Place BitField K => p.valuation) D=FunctionField.RRspace BitField K D := by
  ext x
  rfl

private theorem degree_eq (D : FunctionField.Divisor BitField K) :
    divisorDegree (fun p : Place BitField K => p.degree) D=D.deg := by
  classical
  change D.sum (fun p a => (p.degree:ℤ)*a)=D.sum (fun p a => a*(p.degree:ℤ))
  congr 1
  funext p a
  exact mul_comm _ _

/-- Binary sequence bound from a function field, with the nonspecial
and negative-degree inputs proved by the general Riemann–Roch theorem. -/
theorem sequence_of_intrinsic_places {s : ℕ} (hs : 2≤s) {κ : Fin s → Type*}
    [∀ i,Field (κ i)] [∀ i,Algebra BitField (κ i)]
    (Q : Place BitField K) (rational : Q.degree=1) (S : Fin s → Place BitField K)
    (inj : Function.Injective S) (different : ∀ i,S i≠Q)
    (positive : ∀ i,0<(S i).degree)
    (b : ∀ i,κ i ≃ₗ[BitField] (Fin (S i).degree → BitField))
    (c : (i : Fin s) → ℕ → K →ₗ[BitField] κ i)
    (vanishes : ∀ i a x,(S i).valuation x≤1 →
      ((∀ r : Fin a,c i r x=0) ↔ (S i).valuation x≤WithZero.exp (-(a:ℤ)))) :
    ∃ X : BinaryExpansion s,ExactSequence X (genus BitField K+∑ i,((S i).degree-1)) := by
  letI (D : FunctionField.Divisor BitField K) : FiniteDimensional BitField
      (divisorSpace (fun p : Place BitField K => p.valuation) D) := by
    rw [space_eq,FunctionField.RRspace_eq_chart]
    infer_instance
  apply binary_sequence_of_places hs (fun p : Place BitField K => p.valuation)
    (fun p => p.degree) (genus BitField K) ?_ ?_ Q rational S inj different positive b c vanishes
  · intro D hD
    rw [degree_eq] at hD
    rw [degree_eq,space_eq]
    obtain ⟨C,hC⟩ := FunctionField.exists_isCanonical BitField K
    exact FunctionField.ell_eq_of_deg_ge BitField K hC D hD
  · intro D hD
    rw [degree_eq] at hD
    rw [space_eq,FunctionField.RRspace_eq_chart]
    apply FunctionField.Chart.RRspace_neg_deg
    rwa [FunctionField.Divisor.chart_deg]

end
end ConvexHoles
