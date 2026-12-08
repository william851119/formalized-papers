import TightJoints.Curves.SignedOrders
import TightJoints.LineStages

namespace TightJoints
open Finset Kakeya KKEntropy.Joints
open scoped Classical
noncomputable section
variable {K P L : Type*} [Field K] [Fintype P] {d n : ℕ} (z : P → ℝ)
    (positive : ∀ p, 0 < z p) (o : P → ℕ) (ho : Function.Injective o)
include positive ho

namespace Lines
variable (C : Configuration K P L d)

theorem signed_vanishing (t : ℕ) {f : Poly (Fin d) K} (degree : f.totalDegree ≤ n)
    (conditions : ∀ p, ∀ a ∈ signedTests C n z o p t, C.jet p a f = 0) :
    (∀ p, Vanishes (visits n z o t p) (C.point p) f) ∧
      ∀ l (a : Exponent d), n + ((C.linePoints l).card-1)*a.degree < ∑ q ∈ C.linePoints l, visits n z o t q →
        lineRestriction (C.base l) (C.direction l) (hasse a f) = 0 := by
  apply lemma3_5 C (Curves.Timestamp.ofPriority positive o ho) t degree
  exact fun p a h => conditions p a (recorded_subset_signed C n z positive o p t h)

theorem signed_dimension [Nonempty P] :
    (n+d).choose d ≤ ∑ p, (signedTests C n z o p (Fintype.card (Event P n))).card := by
  apply (corollary3_6 C (Curves.Timestamp.ofPriority positive o ho)).trans
  exact sum_le_sum fun p _ => card_le_card (recorded_subset_signed C n z positive o p _)
end Lines

namespace Curves.Configuration
variable (C : Curves.Configuration K P L d)

theorem signed_vanishing (t : ℕ) {f : Ambient d K} (degree : f.totalDegree ≤ n)
    (conditions : ∀ p, ∀ a ∈ C.signedTests n z o p t, C.derivative p a f = 0) :
    (∀ p, Vanishes (visits n z o t p) (C.point p) f) ∧
    ∀ l (a : Exponent d), (C.curve l).degree*n + (C.curvePoints l).card*a.degree <
      (∑ q ∈ C.curvePoints l, visits n z o t q) + (C.curve l).degree*a.degree →
      hasse a f ∈ (C.curve l).ideal := by
  apply C.lemma5_2 (Timestamp.ofPriority positive o ho) t degree
  exact fun p a h => conditions p a (C.timed_subset_signed n z positive o ho p t h)

theorem signed_dimension [Nonempty P] :
    (n+d).choose d ≤ ∑ p, (C.signedTests n z o p (Fintype.card (Event P n))).card := by
  apply (C.corollary5_3_timed (Timestamp.ofPriority positive o ho)).trans
  exact sum_le_sum fun p _ => card_le_card (C.timed_subset_signed n z positive o ho p _)
end Curves.Configuration
end
end TightJoints
