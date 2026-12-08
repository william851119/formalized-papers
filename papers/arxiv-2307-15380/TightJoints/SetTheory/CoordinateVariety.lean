import TightJoints.SetTheory.CoordinatePolynomial
import KKEntropy.FlatCountsJets
import Mathlib.Data.Nat.Choose.Vandermonde

namespace TightJoints.SetTheory.Coordinate
open Curves Varieties MvPolynomial Finset Module
open scoped Classical
noncomputable section

/-- An affine parametrization equipped with a coordinate projection
which is its left inverse. -/
structure Parameters (K : Type*) [Field K] (k d : ℕ) where
  param : Point k K→ᵃ[K] Point d K
  retract : Point d K→ᵃ[K] Point k K
  left : Function.LeftInverse retract param

variable {K : Type*} [Field K] {k d : ℕ}

namespace Parameters
variable (M : Parameters K k d)

def ideal := RingHom.ker (substitute M.param)

theorem sub_surjective : Function.Surjective (substitute M.param) :=
  fun f => ⟨substitute M.retract f,DFunLike.congr_fun (substitute_left_inverse _ _ M.left) f⟩

def ringEquiv : (Ambient d K ⧸ M.ideal) ≃ₐ[K] Ambient k K :=
  Ideal.quotientKerAlgEquivOfSurjective M.sub_surjective

theorem hilbert_function (n : ℕ) : finrank K (filteredRing M.ideal n)=(n+k).choose k := by
  let T := restrictTotalDegree (Fin k) K n
  have filtered : (filteredRing M.ideal n).map M.ringEquiv.toLinearEquiv.toLinearMap=T := by
    apply le_antisymm
    · rintro _ ⟨_,⟨f,hf,rfl⟩,rfl⟩
      exact (mem_restrictTotalDegree ..).mpr ((degree_substitute ..).trans ((mem_restrictTotalDegree ..).mp hf))
    · intro f hf
      let g := substitute M.retract f
      have low := (degree_substitute M.retract f).trans ((mem_restrictTotalDegree ..).mp hf)
      exact ⟨Ideal.Quotient.mk M.ideal g,⟨g,(mem_restrictTotalDegree ..).mpr low,rfl⟩,
        DFunLike.congr_fun (substitute_left_inverse _ _ M.left) f⟩
  rw [←LinearEquiv.finrank_map_eq M.ringEquiv.toLinearEquiv,filtered]
  have eq : T=restrictSupport K (Kakeya.boundedExponents k n : Set (Kakeya.Exponent k)) := by
    unfold T restrictTotalDegree
    congr 1
    ext b
    exact Kakeya.mem_boundedExponents.symm
  rw [eq]
  exact KKEntropy.Questions.FlatCounts.Jets.dimension

private theorem hilbert_expansion (n k : ℕ) :
    ((n+k).choose k:ℚ) = (n.choose k:ℚ)+∑ i : Fin k, (k.choose (k-i.val):ℚ)*(n.choose i.val:ℚ) := by
  have h := Nat.add_choose_eq n k k
  rw [Nat.sum_antidiagonal_eq_sum_range_succ_mk,sum_range_succ,←Fin.sum_univ_eq_sum_range] at h
  simp only [Nat.sub_self,Nat.choose_zero_right,mul_one] at h
  exact_mod_cast (show (n+k).choose k = n.choose k+∑i : Fin k,k.choose (k-i.val)*n.choose i.val
    by simpa only [Nat.mul_comm,Nat.add_comm] using h)

/-- The coordinate ideal is prime and its Hilbert function has leading
binomial coefficient one, so the flat has degree one. -/
def variety : Variety K d where
  ideal := M.ideal
  prime := RingHom.ker_isPrime _
  dim := k
  degree := 1
  positive := Nat.zero_lt_one
  hilbert := ⟨fun i => (k.choose (k-i.val):ℚ),0,fun n _ => by
    rw [M.hilbert_function,Nat.cast_one,one_mul,hilbert_expansion]⟩

theorem on_param (q : Point k K) : M.variety.On (M.param q) := by
  intro f hf
  change substitute M.param f=0 at hf
  rw [←eval_substitute,hf,map_zero]

theorem smooth (p : Point d K) (h : M.variety.On p) : M.variety.SmoothAt p h := by
  letI : Algebra.Smooth K (Ambient k K) := {}
  letI : Algebra.Smooth K M.variety.Ring := Algebra.Smooth.of_equiv M.ringEquiv.symm
  letI : Algebra.Smooth M.variety.Ring (Localization.Away (1:M.variety.Ring)) := Algebra.Smooth.of_isLocalization_Away 1
  exact ⟨1,by simp,Algebra.Smooth.comp K M.variety.Ring _⟩

end Parameters
end
end TightJoints.SetTheory.Coordinate
