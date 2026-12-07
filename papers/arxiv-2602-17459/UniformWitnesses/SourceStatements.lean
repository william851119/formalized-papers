import UniformWitnesses.Boundary
import UniformWitnesses.DeletionBoundary
import UniformWitnesses.FiberBoundary
import UniformWitnesses.PairBoundary
import UniformWitnesses.ApproxModal

namespace UniformWitnesses
open Finset
noncomputable section

/-- The original lower endpoint in Theorem 1.5. -/
def PrintedNonstar : Prop := ∀ d s n : ℕ, 1≤s → d<2*s → s<d → s+3≤n → d+1≤n →
  ∃ F : Finset (Finset (Fin n)), Uniform F (d+1) ∧ UniformWitness F s ∧
    F.card=(n-1).choose d ∧ ∀ x, F≠star x d

theorem not_printedNonstar : ¬PrintedNonstar := fun h =>
  theorem1_5_boundary (h 4 3 6 (by decide) (by decide) (by decide) (by decide) (by decide))

/-- The equality of the singleton-fiber union and its set of all possible deletions on page 5. -/
def PrintedDeletionCount : Prop := ∀ d s n : ℕ, 1≤s → 2*s≤d → 2*(d+1)≤n →
  ∀ M : System (Fin n) d s, M.F1.card=M.E.card

theorem not_printedDeletionCount : ¬PrintedDeletionCount := by
  intro h
  obtain ⟨M,c,e,_⟩ := DeletionBoundary.strict_image_count
  have eq := h 2 1 10 (by decide) (by decide) (by decide) M
  omega

/-- The count in the proof of Claim 2.9, using the printed disjoint-pair factor. -/
def PrintedMultiplicity : Prop := ∀ d s n : ℕ, 1≤s → 2*s≤d → 2*(d+1)≤n →
  ∀ (M : System (Fin n) d s) (E : Finset (Fin n)), E.card=d →
    (M.pairs.filter (fun p => E∈M.forbidden p.1 p.2)).card ≤ d.choose s*(d-s).choose s

theorem not_printedMultiplicity : ¬PrintedMultiplicity := by
  intro h
  obtain ⟨M,E,sz,fail⟩ := PairBoundary.printed_multiplicity_fails
  exact fail.not_ge (h 4 2 56 (by decide) (by decide) (by decide) M E sz)

/-- The whole-fiber O(L/n) estimate of Claim 2.12 in the maximal-size regime.
The center is required to be a most frequent singleton-model center. -/
def PrintedWholeFibers : Prop := ∀ d s : ℕ, 1≤s → 2*s≤d → ∃ C N : ℕ, ∀ n : ℕ,
  N≤n → 2*(d+1)≤n → ∀ (M : System (Fin n) d s) (x : Fin n), M.Modal x →
  (n-1).choose d≤M.F.card →
  (∑ B∈M.large.filter (x∉·),(M.members B).card)*n ≤ C*(star x d\M.F).card

theorem not_printedWholeFibers : ¬PrintedWholeFibers := by
  intro h
  obtain ⟨C,N,hC⟩ := h 2 1 (by decide) (by decide)
  obtain ⟨M,x,f,centers,loss,positive⟩ := claim2_12_boundary (N+2)
  have modal : M.Modal x := by
    intro y
    have all : M.centered x=M.B1 := filter_true_of_mem (fun B hB => centers B hB)
    rw [all]
    exact card_le_card (filter_subset ..)
  have top : ((N+2+4)-1).choose 2≤M.F.card := by
    rw [f, SmallVC.Polynomial.fullStar_card,Fintype.card_fin]
  have bad := hC (N+2+4) (by omega) (by omega) M x modal top
  rw [loss,mul_zero] at bad
  exact (Nat.mul_pos positive (by omega)).not_ge bad

end
end UniformWitnesses
