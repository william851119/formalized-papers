import ConvexHoles.GenusLift
import ConvexHoles.GenusDimensions
import Mathlib.Algebra.Module.ZMod

namespace ConvexHoles
open Finset Module Submodule WithZero
open scoped WithZero
noncomputable section

variable {P P' K L : Type*} [Field K] [Field L] [Algebra BitField K] [Algebra BitField L]

/-- A quadratic genus estimate using only Riemann–Roch, the actual
place degrees, and explicit local integrality of the defining root.
The rank comparison is made on the genuine divisor spaces, for a
single sufficiently large choice of M. -/
theorem quadratic_genus_upper [DecidableEq P]
    (v : P → Valuation K ℤᵐ⁰) (w : P' → Valuation L ℤᵐ⁰)
    (degree : P → ℕ) (degree' : P' → ℕ) (g g' : ℕ)
    [∀ D,FiniteDimensional BitField (divisorSpace v D)] [∀ D,FiniteDimensional BitField (divisorSpace w D)]
    (rr : ∀ D,2*(g:ℤ)-1≤divisorDegree degree D →
      (finrank BitField (divisorSpace v D):ℤ)=divisorDegree degree D+1-g)
    (rr' : ∀ D,2*(g':ℤ)-1≤divisorDegree degree' D →
      (finrank BitField (divisorSpace w D):ℤ)=divisorDegree degree' D+1-g')
    (finitePoles : ∀ f : K,∃ D : P →₀ ℤ,0≤D ∧ f∈divisorSpace v D)
    (E : K →+* L) (z : L) (coefficient : L →+ K) (pair : ∀ a b,coefficient (E a+E b*z)=b)
    (parent : P' → P) (Q : P) (Q' : P') (rq : degree Q=1) (rq' : degree' Q'=1)
    (S C : Finset P) (separate : Disjoint S C) (nots : Q∉S) (notc : Q∉C)
    (bounds : StepLocalBounds E z v w parent Q Q' S C) :
    g'≤2*g+2*(1+∑ p∈S,degree p)-1 := by
  classical
  let t := ∑ p∈S,degree p
  let M := 2*g+2*g'+2*(1+t)
  let D := Finsupp.single Q (M:ℤ)
  let D' := Finsupp.single Q' (2*(M:ℤ))
  let W := divisorSpace v D
  let U := divisorSpace w D'
  let B := divisorSpace v (coefficientDivisor Q M S)
  let tr := (coefficient.toZModLinearMap 2).domRestrict U
  have large : 2*(g:ℤ)-1≤M := by dsimp [M]; omega
  have maps (a : W) : E a∈U := by
    intro q
    rw [bounds.restrict]
    have h := a.property (parent q)
    by_cases hit : parent q=Q
    · have eq : q=Q' := (bounds.unique_over_infty q).mp hit
      have bound : v (parent q) a≤exp (M:ℤ) := by simpa [D,hit] using h
      have index : bounds.e q=2 := eq ▸ bounds.infinity_index
      simp only [D',eq,Finsupp.single_eq_same]
      subst q
      rw [index,show (2:ℤ)*M=2 • (M:ℤ) by simp,exp_nsmul]
      exact pow_le_pow_left₀ zero_le' bound _
    · have ne : q≠Q' := fun eq => hit ((bounds.unique_over_infty q).mpr eq)
      have bound : v (parent q) a≤1 := by simpa [D,Finsupp.single_eq_of_ne hit] using h
      simp only [D',Finsupp.single_eq_of_ne ne,exp_zero]
      exact pow_le_one₀ zero_le' bound
  let lift := ((E.toAddMonoidHom.toZModLinearMap 2).domRestrict W).codRestrict U maps
  have inject : Function.Injective lift := by
    intro a b eq
    apply Subtype.ext
    exact E.injective (congrArg Subtype.val eq)
  have inKer (a : W) : tr (lift a)=0 := by
    change coefficient (E a)=0
    simpa using pair (a:K) 0
  have attain : B≤LinearMap.range tr := by
    intro b hb
    obtain ⟨a,ha⟩ := lift_root_coefficient v w degree g rr finitePoles E z parent Q Q' rq S C separate notc bounds M large hb
    exact ⟨⟨_,ha⟩,pair a b⟩
  apply genus_bound_via_trace tr lift inject inKer B attain (M:=M) S degree
  · have dg : divisorDegree degree D=(M:ℤ) := by simp [D,divisorDegree,Finsupp.liftAddHom_apply,rq]
    have eq := rr D (dg ▸ large)
    change M+1≤finrank BitField (divisorSpace v D)+g
    rw [dg] at eq
    omega
  · have dg := coefficientDivisor_degree degree Q rq M S nots
    have sum : (∑ p∈S,(degree p:ℤ))=(t:ℤ) := by simp [t]
    rw [sum] at dg
    have eq := rr (coefficientDivisor Q M S) (by rw [dg]; dsimp [M]; omega)
    rw [dg] at eq
    change M+1≤finrank BitField (divisorSpace v (coefficientDivisor Q M S))+g+2*(1+t)
    omega
  · have dg : divisorDegree degree' D'=2*(M:ℤ) := by simp [D',divisorDegree,Finsupp.liftAddHom_apply,rq']
    have eq := rr' D' (by rw [dg]; dsimp [M]; omega)
    rw [dg] at eq
    change finrank BitField (divisorSpace w D')+g'=2*M+1
    omega

end
end ConvexHoles
