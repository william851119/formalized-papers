import HypergraphJoints.ProjectionRanks

namespace HypergraphJoints.Pattern.Configuration
open Finset
open scoped Classical
noncomputable section
variable {d r : ℕ} {K P : Type*} [Field K] [Fintype P] {H : Pattern d r}
    {L : Fin r→Type*} (C : Configuration K H P L)

/-- The omitted alternative in Lemma 4.1 for a flat containing no marked joint. -/
theorem empty_site_rank_sum (tag : P→ℕ) (a : P→ℤ) (n : ℕ) (i : Fin r) (l : L i)
    (off : ∀p,C.point p∉C.flat i l) :
    (∑p,C.rankCount tag a n p i l)=0 ∧
    (∑p,C.rankCount tag a n p i l)<(n+H.dim i).choose (H.dim i) := by
  have zero := sum_eq_zero (s:=univ) (fun p _=>C.rankCount_off tag a n p i l (off p))
  exact ⟨zero,zero.trans_lt (Nat.choose_pos (by omega))⟩

/-- The dimensional lower bound in Lemma 4.8 reverses strictly on the
empty marked configuration. Normalized point weights guarantee nonemptiness
in its application to Theorem 3.1. -/
theorem empty_joint_rank_sum [IsEmpty P] (T : P→H.Tuple L)
    (forms : ∀p,H.Forms L C.flat (C.point p) (T p)) (tag : P→ℕ) (a : P→ℤ) (n : ℕ) :
    (∑p,(C.surviving T forms tag a n p).card)<(n+d).choose d := by
  simpa only [Fintype.sum_empty] using Nat.choose_pos (show d≤n+d by omega)

end
end HypergraphJoints.Pattern.Configuration
