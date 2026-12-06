import Nikodym.ParameterKernel
import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian

/-! Assigning the complete lines of the matching to the components of a hypersurface section. -/

open MvPolynomial
namespace Nikodym

variable {E K : Type*} [Field E] [Field K] [Fintype K] [Algebra K E] [Infinite E] {d : ℕ}

omit [Fintype K] in
theorem restrict_ideal_le (V : Set (Fin d → E)) (P : Finset (Fin d → K))
    (M : MatchingIn V P) (p : P) : Nikodym.vanishingIdeal V ≤
      RingHom.ker (lineRestriction (liftPoint E p.val) (liftPoint E (M.direction p))) := by
  intro f hf
  apply Polynomial.eq_zero_of_infinite_isRoot
  apply Set.Infinite.mono _ Set.infinite_univ
  intro t _
  exact (eval_lineRestriction ..).trans (Nikodym.mem_vanishingIdeal.mp hf _ (M.contained p t))

omit [Fintype K] in
/-- A complete line lies in some minimal-prime component. The assigned points
partition the matching, so the component matchings have exactly the original total size. -/
theorem matching_components (V : Set (Fin d → E)) (P : Finset (Fin d → K))
    (M : MatchingIn V P) (f : GridPolynomial E d)
    (vanish : ∀ p : P, lineRestriction (liftPoint E p.val) (liftPoint E (M.direction p)) f = 0) :
    let J := Nikodym.vanishingIdeal V ⊔ Ideal.span {f}
    ∃ (C : Finset (Ideal (GridPolynomial E d))) (parts : Ideal (GridPolynomial E d) → Finset (Fin d → K)),
      (∀ Q, Q ∈ C ↔ Q ∈ J.minimalPrimes) ∧ (∀ Q ∈ C, Nonempty (MatchingIn (affineZeroLocus Q) (parts Q))) ∧
      P.card = ∑ Q ∈ C, (parts Q).card := by
  classical
  let J := Nikodym.vanishingIdeal V ⊔ Ideal.span {f}
  let C := J.finite_minimalPrimes_of_isNoetherianRing.toFinset
  have comp (p : P) : ∃ Q ∈ J.minimalPrimes,
      Q ≤ RingHom.ker (lineRestriction (liftPoint E p.val) (liftPoint E (M.direction p))) := by
    let φ := lineRestriction (liftPoint E p.val) (liftPoint E (M.direction p))
    letI : (RingHom.ker φ).IsPrime := RingHom.ker_isPrime φ
    apply Ideal.exists_minimalPrimes_le (J := RingHom.ker φ)
    exact sup_le (restrict_ideal_le V P M p) (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (vanish p)))
  choose part memC contained using comp
  let belongs (x : Fin d → K) := if hx : x ∈ P then part ⟨x,hx⟩ else ⊥
  let parts (Q : Ideal (GridPolynomial E d)) := P.filter (fun x ↦ belongs x = Q)
  refine ⟨C,parts,fun _ ↦ Set.Finite.mem_toFinset _,?_,?_⟩
  · intro Q _
    let pt (x : parts Q) : P := ⟨x.val,(Finset.mem_filter.mp x.property).1⟩
    have inPart (x : parts Q) : part (pt x) = Q := by
      simpa [belongs,(pt x).property,pt] using (Finset.mem_filter.mp x.property).2
    refine ⟨⟨fun x ↦ M.direction (pt x),fun x ↦ M.nonzero (pt x),?_,?_⟩⟩
    · intro x t g hg
      have hv := contained (pt x) (inPart x ▸ hg)
      have hzero : lineRestriction (liftPoint E (pt x).val) (liftPoint E (M.direction (pt x))) g = 0 := hv
      exact (eval_lineRestriction _ _ g t).symm.trans ((congrArg (Polynomial.eval t) hzero).trans (Polynomial.eval_zero))
    · intro x t ht
      exact M.isolated (pt x) t (Finset.mem_filter.mp ht).1
  · apply Finset.card_eq_sum_card_fiberwise (s := P) (t := C) (f := belongs)
    intro x hx
    change belongs x ∈ C
    rw [show belongs x = part ⟨x,hx⟩ from dif_pos hx]
    exact Set.Finite.mem_toFinset _ |>.mpr (memC _)

end Nikodym
