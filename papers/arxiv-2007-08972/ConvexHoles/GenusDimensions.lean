import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

namespace ConvexHoles
open Module

variable {k W U F : Type*} [Field k] [AddCommGroup W] [Module k W]
  [AddCommGroup U] [Module k U] [AddCommGroup F] [Module k F] [FiniteDimensional k U]

/-- Independent functions from the base lie in the trace kernel; independent
liftable trace values contribute their full dimension in the image. The
ambient field containing the trace values may be infinite dimensional. -/
theorem dimensions_via_trace (tr : U →ₗ[k] F) (lift : W →ₗ[k] U)
    (injective : Function.Injective lift) (vanish : ∀ w, tr (lift w)=0)
    (B : Submodule k F) (attain : B≤LinearMap.range tr) :
    finrank k W + finrank k B ≤ finrank k U := by
  let into : W →ₗ[k] LinearMap.ker tr := lift.codRestrict _ (fun w => vanish w)
  have nin : Function.Injective into := fun x y eq => injective (congrArg Subtype.val eq)
  have ker := LinearMap.finrank_le_finrank_of_injective nin
  have range := Submodule.finrank_mono attain
  have dimension := tr.finrank_range_add_finrank_ker
  omega

/-- Apply the large-degree Riemann–Roch dimension formulas to the base
space at MQ, the functions with two prescribed zeros at every non-infinity
ramified place, and the upstairs space at 2MQ'. -/
theorem genus_bound_via_trace (tr : U →ₗ[k] F) (lift : W →ₗ[k] U)
    (injective : Function.Injective lift) (vanish : ∀ w, tr (lift w)=0)
    (B : Submodule k F) (attain : B≤LinearMap.range tr)
    {M g g' : ℕ} {ι : Type*} (S : Finset ι) (degree : ι → ℕ)
    (baseRR : M+1 ≤ finrank k W+g)
    (zerosRR : M+1 ≤ finrank k B + g + 2*(1+∑ p∈S, degree p))
    (upstairsRR : finrank k U+g' = 2*M+1) :
    g'≤2*g+2*(1+∑ p∈S, degree p)-1 := by
  have lower := dimensions_via_trace tr lift injective vanish B attain
  omega

end ConvexHoles
