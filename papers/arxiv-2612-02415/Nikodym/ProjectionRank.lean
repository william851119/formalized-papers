import Nikodym.ProjectionPolynomials
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Dimension comparison for projection from a point of the variety. -/

namespace Nikodym
open MvPolynomial
open scoped Classical
noncomputable section
variable {E L : Type*} [Field E] [Field L] [Algebra E L] {d : ℕ}

def boundedImage (φ : GridPolynomial E d →ₐ[E] L) (n : ℕ) : Submodule E L :=
  (restrictTotalDegree (Fin d) E n).map φ.toLinearMap

theorem finrank_boundedImage (φ : GridPolynomial E d →ₐ[E] L) (n : ℕ) :
    Module.finrank E (boundedImage φ n) = hilbertFunctionNat (RingHom.ker φ) n := by
  let e := Ideal.quotientKerEquivRange φ
  let ι := φ.range.val.toLinearMap.comp e.toLinearEquiv.toLinearMap
  let L₀ := ι.comp (boundedClasses (RingHom.ker φ) n).subtype
  have inj : Function.Injective L₀ := Subtype.val_injective.comp (e.injective.comp Subtype.val_injective)
  have eR : LinearMap.range L₀ = boundedImage φ n := by
    ext y
    constructor
    · rintro ⟨⟨_, f, df, rfl⟩, rfl⟩
      exact ⟨f, df, rfl⟩
    · rintro ⟨f, df, rfl⟩
      exact ⟨⟨Ideal.Quotient.mk _ f, f, df, rfl⟩, rfl⟩
  rw [← eR]
  exact LinearMap.finrank_range_of_inj inj

variable (I : Ideal (GridPolynomial E d)) (ι : (GridPolynomial E d ⧸ I) →ₐ[E] L)

def ambientCoordinates (i : Fin d) : L := ι (Ideal.Quotient.mk I (X i))
def centeredFraction (p : Fin d → E) (i : Fin d) : L := ambientCoordinates I ι i - algebraMap E L (p i)
def projectionCoordinates (p : Fin d → E) (j i : Fin d) : L := centeredFraction I ι p i / centeredFraction I ι p j
def projectedIdeal (p : Fin d → E) (j : Fin d) : Ideal (GridPolynomial E d) :=
  RingHom.ker (aeval (R := E) (projectionCoordinates I ι p j))

theorem eval_ambientCoordinates :
    aeval (R := E) (ambientCoordinates I ι) = ι.comp (Ideal.Quotient.mkₐ E I) := by
  ext i
  simp only [aeval_X]
  rfl

theorem projection_hilbert_gap (p : Fin d → E) (j : Fin d) (hz : centeredFraction I ι p j ≠ 0) (n : ℕ) :
    hilbertFunctionNat (projectedIdeal I ι p j) n + hilbertSamuelNat I p n ≤ hilbertFunctionNat I n := by
  let J := localJetIdeal I p n
  let W := boundedClasses I n
  let π : W →ₗ[E] (GridPolynomial E d ⧸ J) :=
    (Ideal.Quotient.factorₐ E (show I ≤ J from le_sup_right)).toLinearMap.comp W.subtype
  have hs : Function.Surjective π := by
    intro a
    obtain ⟨f,rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨g,dg,eg⟩ := bounded_single_jet p n f
    refine ⟨⟨Ideal.Quotient.mk I g, g, (mem_restrictTotalDegree ..).mpr (dg.trans (Nat.sub_le ..)), rfl⟩, ?_⟩
    let fac := Ideal.Quotient.factorₐ E (show RingHom.ker (eval p)^n ≤ J from le_sup_left)
    exact congrArg fac eg
  let ψ := aeval (R := E) (projectionCoordinates I ι p j)
  let A := boundedImage ψ n
  let hmul : A →ₗ[E] L := (Algebra.lmul E L (centeredFraction I ι p j ^ n)).comp A.subtype
  let inclusion : LinearMap.ker π →ₗ[E] L := (ι.toLinearMap.comp W.subtype).comp (LinearMap.ker π).subtype
  have hii : Function.Injective hmul := fun x y h => Subtype.ext (mul_left_cancel₀ (pow_ne_zero n hz) h)
  have inc : LinearMap.range hmul ≤ LinearMap.range inclusion := by
    rintro _ ⟨⟨_, f, df, rfl⟩, rfl⟩
    have df' := (mem_restrictTotalDegree ..).mp df
    let g := projectionLift p j n f
    let wg : W := ⟨Ideal.Quotient.mk I g, g, (mem_restrictTotalDegree ..).mpr (projectionLift_degree p j n f df'), rfl⟩
    have zer : wg ∈ LinearMap.ker π := Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.mem_sup_left (projectionLift_mem_jet p j n f df'))
    refine ⟨⟨wg,zer⟩, ?_⟩
    have eq := eval_projectionLift (ambientCoordinates I ι) p j hz n f df'
    rw [eval_ambientCoordinates] at eq
    exact eq
  haveI : Module.Finite E W := by dsimp only [W, boundedClasses]; infer_instance
  haveI : Module.Finite E (LinearMap.range inclusion) := Module.Finite.range inclusion
  have hlow := (Submodule.finrank_mono inc).trans inclusion.finrank_range_le
  rw [LinearMap.finrank_range_of_inj hii] at hlow
  change Module.finrank E (boundedImage ψ n) ≤ _ at hlow
  rw [finrank_boundedImage] at hlow
  have hsum := π.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hs, finrank_top] at hsum
  change hilbertFunctionNat (RingHom.ker ψ) n + Module.finrank E (GridPolynomial E d ⧸ J) ≤ Module.finrank E W
  omega

end
end Nikodym
