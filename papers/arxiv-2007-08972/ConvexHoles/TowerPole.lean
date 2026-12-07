import ConvexHoles.TowerIrreducible
import Mathlib.Algebra.QuadraticAlgebra.Basic

namespace ConvexHoles.Tower
open Polynomial WithZero
open scoped CharTwo WithZero
noncomputable section

variable {K : Type} [Field K] [CharP K 2]

/-- The two terms of the norm have distinct pole parities. This
prevents cancellation at the unique ramified place over infinity. -/
theorem norm_at_simple_pole (v : Valuation K ℤᵐ⁰) {x : K} (simple : v x=exp (1:ℤ))
    (a b : K) : v (a^2+a*b+x^3*b^2) = max ((v a)^2) (exp (3:ℤ)*(v b)^2) := by
  have vx : v (x^3)=exp (3:ℤ) := by rw [map_pow,simple,←exp_nsmul]; rfl
  by_cases az : a=0
  · simp [az,map_pow,vx,map_mul]
  by_cases bz : b=0
  · simp [bz,map_pow]
  obtain ⟨A,hA⟩ : ∃ A : ℤ, v a=exp A := ⟨_,(exp_log ((v.ne_zero_iff).mpr az)).symm⟩
  obtain ⟨B,hB⟩ : ∃ B : ℤ, v b=exp B := ⟨_,(exp_log ((v.ne_zero_iff).mpr bz)).symm⟩
  have Aeq : v (a^2)=exp (2*A) := by rw [map_pow,hA,←exp_nsmul]; rfl
  have Beq : v (x^3*b^2)=exp (3+2*B) := by rw [map_mul,vx,map_pow,hB,←exp_nsmul,←exp_add]; rfl
  have AB : v (a*b)=exp (A+B) := by rw [map_mul,hA,hB,exp_add]
  rw [show a^2+a*b+x^3*b^2=(a^2+x^3*b^2)+a*b by ring,←map_pow,←vx,←map_pow,←map_mul]
  by_cases lt : 2*A < 3+2*B
  · have h : v (a^2)<v (x^3*b^2) := by rw [Aeq,Beq,exp_lt_exp]; exact lt
    have hh := v.map_add_eq_of_lt_right h
    rw [v.map_add_eq_of_lt_left (by rw [hh,AB,Beq,exp_lt_exp]; omega),hh,max_eq_right h.le]
  · have h : v (x^3*b^2)<v (a^2) := by rw [Aeq,Beq,exp_lt_exp]; omega
    have hh := v.map_add_eq_of_lt_left h
    rw [v.map_add_eq_of_lt_left (by rw [hh,AB,Aeq,exp_lt_exp]; omega),hh,max_eq_left h.le]

private abbrev PairAlgebra (x : K) := QuadraticAlgebra K (x^3) 1

private def generator (x : K) : PairAlgebra x := ⟨0,1⟩

private def toPair (x : K) : AdjoinRoot (stepPolynomial x) →+* PairAlgebra x :=
  AdjoinRoot.lift (algebraMap K _) (generator x) (by
    simp only [stepPolynomial,eval₂_sub,eval₂_add,eval₂_pow,eval₂_X,eval₂_C,QuadraticAlgebra.algebraMap_eq]
    apply QuadraticAlgebra.ext <;> simp [generator,pow_two])

/-- The coefficient of the Artin–Schreier root, used in the genus
estimate. On a+bz it is b, the field trace in characteristic two. -/
def rootCoefficient (x : K) : AdjoinRoot (stepPolynomial x) →+ K where
  toFun a := (toPair x a).im
  map_zero' := by simp
  map_add' a b := by simp

theorem rootCoefficient_pair (x a b : K) :
    rootCoefficient x (AdjoinRoot.of (stepPolynomial x) a +
      AdjoinRoot.of (stepPolynomial x) b * AdjoinRoot.root (stepPolynomial x))=b := by
  change (toPair x _).im=_
  simp [toPair,generator]

private def normPole (v : Valuation K ℤᵐ⁰) {x : K} (simple : v x=exp (1:ℤ)) :
    Valuation (PairAlgebra x) ℤᵐ⁰ := by
  have form (y : PairAlgebra x) : v (QuadraticAlgebra.norm y)=
      max ((v y.re)^2) (exp (3:ℤ)*(v y.im)^2) := by
    rw [QuadraticAlgebra.norm_def,CharTwo.sub_eq_add,one_mul,
      show y.re*y.re+y.re*y.im+x^3*y.im*y.im=y.re^2+y.re*y.im+x^3*y.im^2 by ring]
    exact norm_at_simple_pole v simple _ _
  refine { toFun := fun y => v (QuadraticAlgebra.norm y)
           map_zero' := by simp
           map_one' := by simp
           map_mul' := by intro a b; simp
           map_add_le_max' := ?_ }
  intro a b
  rw [form,form,form,QuadraticAlgebra.re_add,QuadraticAlgebra.im_add]
  apply max_le
  · rcases v.map_add' a.re b.re with h|h
    · exact (pow_le_pow_left₀ zero_le' h 2).trans ((le_max_left ..).trans (le_max_left ..))
    · exact (pow_le_pow_left₀ zero_le' h 2).trans ((le_max_left ..).trans (le_max_right ..))
  · rcases v.map_add' a.im b.im with h|h
    · exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zero_le' h 2) zero_le').trans ((le_max_right ..).trans (le_max_left ..))
    · exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zero_le' h 2) zero_le').trans ((le_max_right ..).trans (le_max_right ..))

/-- The explicit discrete valuation on the next function field. -/
def nextPole (v : Valuation K ℤᵐ⁰) {x : K} (simple : v x=exp (1:ℤ))
    [Fact (Irreducible (stepPolynomial x))] : Valuation (AdjoinRoot (stepPolynomial x)) ℤᵐ⁰ :=
  (normPole v simple).comap (toPair x)

/-- Explicit valuation of the two coordinates. An integral element has
integral constant coordinate and its z-coordinate term has strictly
positive order because its pole order is odd. -/
theorem nextPole_pair (v : Valuation K ℤᵐ⁰) {x : K} (simple : v x=exp (1:ℤ))
    [Fact (Irreducible (stepPolynomial x))] (a b : K) :
    nextPole v simple (AdjoinRoot.of (stepPolynomial x) a +
      AdjoinRoot.of (stepPolynomial x) b * AdjoinRoot.root (stepPolynomial x)) =
      max ((v a)^2) (exp (3:ℤ)*(v b)^2) := by
  change v (QuadraticAlgebra.norm (toPair x _))=_
  simp only [map_add,map_mul,toPair,AdjoinRoot.lift_of,AdjoinRoot.lift_root]
  rw [QuadraticAlgebra.norm_def,CharTwo.sub_eq_add]
  simpa [generator,pow_two,mul_assoc] using norm_at_simple_pole v simple a b

theorem nextPole_base (v : Valuation K ℤᵐ⁰) {x : K} (simple : v x=exp (1:ℤ))
    [Fact (Irreducible (stepPolynomial x))] (a : K) :
    nextPole v simple (AdjoinRoot.of (stepPolynomial x) a)=(v a)^2 := by
  change v (QuadraticAlgebra.norm (toPair x (AdjoinRoot.of (stepPolynomial x) a)))=_
  rw [toPair,AdjoinRoot.lift_of,QuadraticAlgebra.norm_algebraMap,map_pow]

theorem nextPole_x (v : Valuation K ℤᵐ⁰) {x : K} (simple : v x=exp (1:ℤ))
    [Fact (Irreducible (stepPolynomial x))] :
    nextPole v simple (AdjoinRoot.root (stepPolynomial x) / AdjoinRoot.of (stepPolynomial x) x)=exp (1:ℤ) := by
  have root : nextPole v simple (AdjoinRoot.root (stepPolynomial x))=exp (3:ℤ) := by
    change v (QuadraticAlgebra.norm (toPair x (AdjoinRoot.root (stepPolynomial x))))=_
    rw [toPair,AdjoinRoot.lift_root,QuadraticAlgebra.norm_def]
    simp [generator,simple,←exp_nsmul]
  rw [map_div₀,root,nextPole_base,simple,←exp_nsmul,←exp_sub]
  rfl

end
end ConvexHoles.Tower
