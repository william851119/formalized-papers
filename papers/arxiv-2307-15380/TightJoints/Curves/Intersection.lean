import TightJoints.Curves.Bezout
import TightJoints.Curves.LocalLength
import TightJoints.Curves.PointIdeal
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.Ideal.Quotient.Noetherian

namespace TightJoints.Curves.Curve

open Module Finset MvPolynomial
noncomputable section
variable {d : ℕ} {K : Type*} [Field K] (C : Curve d K)

/-- Proposition 2.12. Any finite selection of rational points, including
singular ones, contributes its ambient multiplicities to Bézout's bound. -/
theorem proposition2_12 (S : Finset (Point d K)) (onCurve : ∀ p ∈ S, C.On p)
    (r : Point d K → ℕ) (f : Ambient d K) (jets : ∀ p ∈ S, Kakeya.Vanishes (r p) p f)
    (many : C.degree * f.totalDegree < ∑ p ∈ S, r p) : f ∈ C.ideal := by
  classical
  by_contra nonzero
  let I := Ideal.span {C.restrict f}
  let m (p : ↥S) := C.pointIdeal p.val (onCurve p.val p.property)
  let J (p : ↥S) := m p ^ r p.val
  let B := C.Ring ⧸ I
  have dim := C.bezout_quotient f nonzero
  haveI : FiniteDimensional K B := dim.1
  have le (p : ↥S) : I ≤ J p := ((J p).span_singleton_le_iff_mem).mpr
    (C.restrict_mem_power p.val (onCurve p.val p.property) (jets p.val p.property))
  let q (p : ↥S) := Ideal.Quotient.factorₐ K (le p)
  haveI (p : ↥S) : FiniteDimensional K (C.Ring ⧸ J p) :=
    Module.Finite.of_surjective (q p).toLinearMap (Ideal.Quotient.factor_surjective (le p))
  letI (p : ↥S) : Module.Free K (C.Ring ⧸ J p) := Module.Free.of_divisionRing K _
  have coprime : Pairwise (fun p q => IsCoprime (J p) (J q)) := by
    intro p q ne
    have diff : m p ≠ m q := C.pointIdeal_ne _ _ (fun eq => ne (Subtype.ext eq))
    exact (Ideal.isCoprime_iff_sup_eq.mpr ((C.pointIdeal_maximal _ _).coprime_of_ne
      (C.pointIdeal_maximal _ _) diff)).pow
  let Q := LinearMap.pi (fun p => (q p).toLinearMap)
  have onto : Function.Surjective Q := by
    intro x
    obtain ⟨a,ha⟩ := Ideal.pi_quotient_surjective coprime x
    exact ⟨Ideal.Quotient.mk I a, funext ha⟩
  have localBound (p : ↥S) : r p.val ≤ finrank K (C.Ring ⧸ J p) :=
    power_colength (m p) (C.pointIdeal_maximal _ _).ne_top (C.pointIdeal_nonzero _ _) (r p.val)
  have count : ∑ p ∈ S, r p ≤ finrank K B := calc
    _ = ∑ p : ↥S, r p.val := S.sum_coe_sort r |>.symm
    _ ≤ ∑ p : ↥S, finrank K (C.Ring ⧸ J p) := sum_le_sum fun p _ => localBound p
    _ = finrank K (∀ p : ↥S, C.Ring ⧸ J p) := (Module.finrank_pi_fintype K).symm
    _ ≤ _ := Q.finrank_le_finrank_of_surjective onto
  exact many.not_ge (count.trans dim.2)

/-- Lemma 5.1 without division. At t marked points on a degree-D curve,
an a-th derivative restricts to zero when D·n+t·a is less than Σr+D·a. -/
theorem lemma5_1 (S : Finset (Point d K)) (onCurve : ∀ p ∈ S, C.On p)
    (r : Point d K → ℕ) (f : Ambient d K) (jets : ∀ p ∈ S, Kakeya.Vanishes (r p) p f)
    {n : ℕ} (degree : f.totalDegree ≤ n) (a : Fin d →₀ ℕ)
    (bound : C.degree*n + S.card*a.degree < (∑ p ∈ S, r p) + C.degree*a.degree) :
    Kakeya.hasse a f ∈ C.ideal := by
  by_cases tooHigh : f.totalDegree < a.degree
  · rw [Kakeya.hasse_eq_zero_of_totalDegree_lt _ _ tooHigh]
    exact C.ideal.zero_mem
  have dt := Kakeya.hasse_totalDegree_le a f
  have deg : (Kakeya.hasse a f).totalDegree + a.degree ≤ n := by omega
  apply C.proposition2_12 S onCurve (fun p => r p - a.degree) _
    (fun p hp => KKEntropy.Joints.derivative_vanishes (jets p hp) a)
  have l : ∑ p ∈ S, r p ≤ (∑ p ∈ S, (r p-a.degree)) + S.card*a.degree := by
    rw [← Nat.nsmul_eq_mul, ← sum_const, ← sum_add_distrib]
    exact sum_le_sum fun p _ => by omega
  have upper := Nat.mul_le_mul_left C.degree deg
  rw [Nat.mul_add] at upper
  omega

end
end TightJoints.Curves.Curve
