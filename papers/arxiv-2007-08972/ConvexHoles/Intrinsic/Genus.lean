import ConvexHoles.Intrinsic.Poles
import ConvexHoles.GenusLocal
import RiemannRoch.CoordinateFree.RiemannRoch
namespace ConvexHoles
open FunctionField Module
open scoped WithZero Polynomial RatFunc
noncomputable section

variable {K : Type*} [Field K] [Algebra BitField K]
  [Algebra BitField[X] K] [Algebra BitField⟮X⟯ K]
  [IsScalarTower BitField BitField[X] K] [IsScalarTower BitField[X] BitField⟮X⟯ K]
  [FunctionField BitField K] [Algebra.IsSeparable BitField⟮X⟯ K]

instance intrinsic_space_dimension (D : FunctionField.Divisor BitField K) :
    FiniteDimensional BitField (divisorSpace (fun p : Place BitField K => p.valuation) D) := by
  have eq : divisorSpace (fun p : Place BitField K => p.valuation) D=FunctionField.RRspace BitField K D := by ext; rfl
  rw [eq,FunctionField.RRspace_eq_chart]
  infer_instance

theorem intrinsic_large_divisor [FunctionField.IsFullConstantField BitField K]
    (D : FunctionField.Divisor BitField K)
    (large : 2*(FunctionField.genus BitField K:ℤ)-1≤divisorDegree (fun p : Place BitField K => p.degree) D) :
    (finrank BitField (divisorSpace (fun p : Place BitField K => p.valuation) D):ℤ)=
      divisorDegree (fun p : Place BitField K => p.degree) D+1-FunctionField.genus BitField K := by
  have eq : divisorSpace (fun p : Place BitField K => p.valuation) D=FunctionField.RRspace BitField K D := by ext; rfl
  have degree : divisorDegree (fun p : Place BitField K => p.degree) D=D.deg := by
    change D.sum (fun p a => (p.degree:ℤ)*a)=D.sum (fun p a => a*(p.degree:ℤ))
    congr 1
    funext p a
    exact mul_comm _ _
  rw [degree] at large
  rw [degree,eq]
  obtain ⟨C,hC⟩ := FunctionField.exists_isCanonical BitField K
  exact FunctionField.ell_eq_of_deg_ge BitField K hC D large

end
end ConvexHoles
