import Nikodym.AmbientMatching
import Nikodym.VarietyMatching
import Nikodym.VarietyInduction
import Nikodym.CuttingPolynomial
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

namespace Nikodym

universe u
variable {K : Type u} [Field K] [Fintype K] {E : Type*} [Field E] [IsAlgClosed E] [Algebra K E] {d : ℕ}

/-- One field-independent choice of the constant in Theorems 1.1, 1.2 and 2.1. -/
def upperConstant (d : ℕ) := 2*denseConstant d+d^d+d+1

theorem matching_size_upper (V : Set (Fin d → E)) [(vanishingIdeal V).IsPrime]
    (P : Finset (Fin d → K)) (M : MatchingIn V P) (r : ℕ)
    (dim : Algebra.trdeg E (GridPolynomial E d ⧸ vanishingIdeal V) = r) :
    (P.card:ℝ) ≤ upperConstant d*(Fintype.card K:ℝ)^upperExponent r*(affineMultiplicity (vanishingIdeal V):ℝ) := by
  apply induction_from_cut (upperConstant d) (Nat.le_add_left 1 _) _ r V P M dim
  intro W inst T L s hs _ hdim
  obtain ⟨f,degree,⟨x,hx,nz⟩,lines⟩ := cutting_polynomial W T L hs hdim
  refine ⟨f,degree.trans ?_,fun hf ↦ nz (mem_vanishingIdeal.mp hf x hx),lines⟩
  apply Nat.mul_le_mul_right
  apply Nat.mul_le_mul_right
  exact Nat.le_succ _

/-- Theorem 2.1, with the maximum taken over all matchings in the variety. -/
theorem variety_matching_upper (V : Set (Fin d → E)) [(vanishingIdeal V).IsPrime] (r : ℕ)
    (dim : Algebra.trdeg E (GridPolynomial E d ⧸ vanishingIdeal V) = r) :
    (varietyIM K V:ℝ) ≤ upperConstant d*(Fintype.card K:ℝ)^upperExponent r*(affineDegree (vanishingIdeal V):ℝ) := by
  obtain ⟨P,⟨M⟩,eq⟩ := varietyIM_attained K V
  have cast : (affineDegree (vanishingIdeal V):ℝ) = (affineMultiplicity (vanishingIdeal V):ℝ) := by
    exact_mod_cast affineDegree_cast (vanishingIdeal V)
  rw [← eq,cast]
  exact matching_size_upper V P M r dim

/-- Theorem 1.2, including all prime-power field sizes. -/
theorem induced_matching_upper (K : Type*) [Field K] [Fintype K] (d : ℕ) :
    (IM K d:ℝ) ≤ upperConstant d*(Fintype.card K:ℝ)^upperExponent d := by
  classical
  let E := AlgebraicClosure K
  let I : Ideal (GridPolynomial E d) := ⊥
  let V := affineZeroLocus I
  haveI : I.IsPrime := Ideal.isPrime_bot
  have eq : vanishingIdeal V = I := vanishingIdeal_affineZeroLocus I
  haveI : (vanishingIdeal V).IsPrime := by rw [eq]; infer_instance
  obtain ⟨N,hN,maxN⟩ := IM_attained_as_weak_complement (K := K) (d := d)
  let P := (Nᶜ).toFinset
  have inc : IsInducedMatching (P : Set (Point K d)) := by simpa [P] using (weak_iff_compl_matching N).mp hN
  have M := (matchingIn_full_space E P inc).some
  have b := matching_size_upper V P M d (by rw [eq]; exact full_space_trdeg E d)
  have card : P.card = IM K d := (Set.ncard_eq_toFinset_card' Nᶜ).symm.trans maxN
  simpa only [eq,card,show affineMultiplicity I=1 from full_space_multiplicity E d,Rat.cast_one,mul_one] using b

theorem weak_nikodym_lower (K : Type*) [Field K] [Fintype K] (d : ℕ)
    (N : Set (Point K d)) (hN : IsWeakNikodym N) :
    (Fintype.card K:ℝ)^d-upperConstant d*(Fintype.card K:ℝ)^upperExponent d ≤ N.ncard :=
  (weak_lower_iff_IM_upper _).mpr (induced_matching_upper K d) N hN

end Nikodym
