import Nikodym.UpperTheorems
import Nikodym.LowerConstruction

namespace Nikodym

universe u

/-- Theorem 1.1. The lower estimate holds for weak sets over all finite fields.
The construction gives strong Nikodym sets for all sufficiently large primes. -/
theorem finite_field_nikodym (d : ℕ) (hd : 2 ≤ d) :
    (∃ C > (0:ℝ), ∀ (K : Type u) [Field K] [Fintype K] (N : Set (Point K d)), IsWeakNikodym N →
      (Fintype.card K:ℝ)^d-C*(Fintype.card K:ℝ)^upperExponent d ≤ N.ncard) ∧
    (∀ ε > (0:ℝ), ∃ Q : ℕ, 0 < Q ∧ ∀ (q : ℕ) [Fact q.Prime], Q ≤ q →
      ∃ N : Set (Point (ZMod q) d), IsNikodym N ∧
        (N.ncard:ℝ) ≤ (q:ℝ)^d-(q:ℝ)^(upperExponent d-ε)) := by
  constructor
  · exact ⟨upperConstant d,by unfold upperConstant; positivity,fun K _ _ N h ↦ weak_nikodym_lower K d N h⟩
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show d ≠ 0 by omega)
    intro ε hε
    simpa only [upperExponent_succ] using nikodym_construction k (by omega) ε hε

end Nikodym
