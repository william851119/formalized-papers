import Nikodym.CutComponents
import Nikodym.SectionDimension

namespace Nikodym
open MvPolynomial

variable {E K : Type*} [Field E] [Field K] [Algebra K E] {d : ℕ}

private noncomputable def restrictAlg (p v : Fin d → E) : GridPolynomial E d →ₐ[E] Polynomial E :=
  { lineRestriction p v with commutes' := fun x ↦ by simp [lineRestriction] }

private theorem restriction_surjective (p v : Fin d → E) (hv : v ≠ 0) :
    Function.Surjective (restrictAlg p v) := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hv
  have vi : v i ≠ 0 := hi
  let t : GridPolynomial E d := (X i-C (p i))*C (v i)⁻¹
  have x : restrictAlg p v t = Polynomial.X := by
    simp [t,restrictAlg,lineRestriction]
    rw [mul_assoc,mul_comm Polynomial.X,← mul_assoc,← Polynomial.C_mul,mul_inv_cancel₀ vi]
    simp
  have id : (restrictAlg p v).comp (Polynomial.aeval t) = AlgHom.id E (Polynomial E) := by
    ext
    simp [x]
  exact fun f ↦ ⟨Polynomial.aeval t f,AlgHom.congr_fun id f⟩

theorem line_kernel_dimension (p v : Fin d → E) (hv : v ≠ 0) :
    Algebra.trdeg E (GridPolynomial E d ⧸ RingHom.ker (lineRestriction p v)) = 1 := by
  have eq := (Ideal.quotientKerAlgEquivOfSurjective (restriction_surjective p v hv)).trdeg_eq
  exact eq.trans Polynomial.trdeg_of_isDomain

private theorem lift_ne_zero {v : Fin d → K} (hv : v ≠ 0) : liftPoint E v ≠ 0 := by
  intro eq
  apply hv
  funext i
  exact (algebraMap K E).injective (by simpa [liftPoint] using congrFun eq i)

variable [Infinite E]

theorem zero_dimensional_matching (V : Set (Fin d → E)) (P : Finset (Fin d → K))
    (M : MatchingIn V P) (dim : Algebra.trdeg E (GridPolynomial E d ⧸ vanishingIdeal V) = 0) :
    P.card = 0 := by
  by_contra ne
  obtain ⟨p,hp⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero ne)
  let t : P := ⟨p,hp⟩
  let J := RingHom.ker (lineRestriction (liftPoint E p) (liftPoint E (M.direction t)))
  have le := restrict_ideal_le V P M t
  have bound := trdeg_le_of_surjective (Ideal.Quotient.factorₐ E le) (Ideal.Quotient.factor_surjective le)
  have one := line_kernel_dimension (liftPoint E p) (liftPoint E (M.direction t)) (lift_ne_zero (M.nonzero t))
  rw [one,dim] at bound
  simp at bound

theorem curve_matching (V : Set (Fin d → E)) [(vanishingIdeal V).IsPrime]
    (P : Finset (Fin d → K)) (M : MatchingIn V P)
    (dim : Algebra.trdeg E (GridPolynomial E d ⧸ vanishingIdeal V) = 1) : P.card ≤ 1 := by
  classical
  apply Finset.card_le_one.mpr
  intro p hp a ha
  let t : P := ⟨p,hp⟩
  let v := M.direction t
  obtain ⟨i,hi⟩ := Function.ne_iff.mp (M.nonzero t)
  have vi : v i ≠ 0 := hi
  let φ := lineRestriction (liftPoint E p) (liftPoint E v)
  haveI : (RingHom.ker φ).IsPrime := RingHom.ker_isPrime φ
  have le : vanishingIdeal V ≤ RingHom.ker φ := restrict_ideal_le V P M t
  have eq : vanishingIdeal V = RingHom.ker φ := by
    by_contra ne
    have lt := trdeg_prime_lt_of_lt _ _ (lt_of_le_of_ne le ne)
    rw [line_kernel_dimension _ _ (lift_ne_zero (M.nonzero t)),dim] at lt
    exact lt_irrefl _ lt
  let u := (a i-p i)/(v i)
  have atZero : linePoint (liftPoint E a) (liftPoint E (M.direction ⟨a,ha⟩)) 0 = liftPoint E a := by
    funext j
    simp [linePoint]
  have inV : liftPoint E a ∈ V := atZero ▸ M.contained ⟨a,ha⟩ 0
  have found : linePoint p v u = a := by
    funext j
    let rel : GridPolynomial E d := C (algebraMap K E (v i))*(X j-C (algebraMap K E (p j))) -
      C (algebraMap K E (v j))*(X i-C (algebraMap K E (p i)))
    have mem : rel ∈ RingHom.ker φ := by
      change φ rel = 0
      simp [φ,rel,lineRestriction,liftPoint]
      ring
    have zero := mem_vanishingIdeal.mp (eq ▸ mem) _ inV
    have raw : v i*(a j-p j)-v j*(a i-p i) = 0 := by
      apply (algebraMap K E).injective
      simpa [rel,liftPoint] using zero
    change p j + ((a i-p i)/v i)*v j = a j
    field_simp
    linear_combination -raw
  have uz := M.isolated t u (found ▸ ha)
  rw [uz] at found
  exact (show linePoint p v 0 = p by funext j; simp [linePoint]).symm.trans found

end Nikodym
