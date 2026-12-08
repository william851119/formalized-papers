import HypergraphJoints.ComplementCover
import HypergraphJoints.LoomisWhitney

namespace HypergraphJoints.Pattern
open Finset Real
open scoped Classical
noncomputable section
variable {d r : ℕ} (H : Pattern d r) {w : H.Edge → ℝ} (hw : H.Covers w) (hd : 0 < d)

include hw hd in
/-- Lemma 4.7. Each global multiindex projects to an allowed local multiindex at
every complementary coordinate set. The alphabet `Fin (n+1)` accommodates the
individual orders of all monomials of total degree at most n. -/
theorem lemma4_7 (n : ℕ) (T : Finset (Fin d → Fin (n+1)))
    (G : (e : H.Edge) → Finset (H.mask (.inl e) → Fin (n+1)))
    (accepted : ∀ x∈T, ∀ e, (fun j : H.mask (.inl e) => x j) ∈ G e) :
    (T.card : ℝ) / (n+1 : ℝ)^d ≤
      ∏ e, (((G e).card : ℝ) / (n+1 : ℝ)^(H.dim e.1)) ^ (w e / (H.total w-1)) := by
  rcases T.eq_empty_or_nonempty with zero|live
  · rw [zero,card_empty,Nat.cast_zero,zero_div]
    exact prod_nonneg fun e _ => rpow_nonneg (by positivity) _
  let q : ℝ := n + 1
  have qp : 0 < q := by dsimp [q]; positivity
  have gp (e : H.Edge) : 0 < ((G e).card : ℝ) :=
    Nat.cast_pos.mpr (card_pos.mpr ⟨_,accepted live.choose live.choose_spec e⟩)
  let A : (z : H.Edge ⊕ Fin d) → Finset ((H.mask z) → Fin (n+1))
    | .inl e => G e
    | .inr _ => univ
  have restricted (x) (hx : x ∈ T) (z : H.Edge ⊕ Fin d) :
      (fun j : H.mask z => x j) ∈ A z := by
    cases z with
    | inl e => exact accepted x hx e
    | inr j => exact mem_univ _
  have raw := projection_log_bound T live H.mask H.dualWeight (H.dual_nonneg hw hd)
    (fun j => (H.dual_exact hw hd j).ge) A restricted
  rw [Fintype.sum_sum_type] at raw
  have slice (j : Fin d) : ((A (.inr j)).card : ℝ) = q := by
    simp [A,mask,Fintype.card_pi,q]
  simp only [A,dualWeight] at raw
  change log (T.card : ℝ) ≤ (∑ e, (w e / (H.total w-1)) * log (G e).card) +
    (∑ j, (H.load w j-1) / (H.total w-1) * log ((A (.inr j)).card : ℝ)) at raw
  simp_rw [slice] at raw
  rw [←sum_mul] at raw
  have num : 0 < (T.card : ℝ) / q^d := div_pos (Nat.cast_pos.mpr (card_pos.mpr live)) (pow_pos qp _)
  have localpos (e : H.Edge) : 0 < ((G e).card : ℝ) / q^(H.dim e.1) := div_pos (gp e) (pow_pos qp _)
  apply (log_le_log_iff num (prod_pos fun e _ => rpow_pos_of_pos (localpos e) _)).mp
  rw [log_div (Nat.cast_pos.mpr (card_pos.mpr live)).ne' (pow_pos qp _).ne',
    log_prod (fun e _ => (rpow_pos_of_pos (localpos e) _).ne')]
  simp_rw [log_rpow (localpos _), log_div (gp _).ne' (pow_pos qp _).ne', log_pow, mul_sub,
    sum_sub_distrib, ←mul_assoc, ←sum_mul]
  have dim := congrArg (fun t : ℝ => t * log q) (H.dual_dimension hw hd)
  change ((∑ e : H.Edge, w e / (H.total w-1) * H.dim e.1) +
    ∑ j, (H.load w j-1)/(H.total w-1)) * log q = (d : ℝ)*log q at dim
  rw [add_mul] at dim
  linarith

end
end HypergraphJoints.Pattern
