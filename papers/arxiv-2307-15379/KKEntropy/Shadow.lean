import KKEntropy.Pair
import KKEntropy.ShadowScalar

namespace KKEntropy.Forbidding
open Finset Real CliquePowers.Entropy
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {d : ℕ} {c : ℕ→ℕ}
variable (F : Forbidding V d c) (B : Finset (Finset V))

/-- The successive conditional entropy factors drop by the number of additional
forbidden extensions. Sampling uniformly from the union weights each block
by its number of good full tuples. -/
theorem profile_step (comp : ∀ S∈B, F.Compatible S)
    (disj : (B:Set (Finset V)).PairwiseDisjoint (fun S => F.tuples S d))
    (ne : (F.family B).Nonempty) (k : ℕ) (h : k+2≤d) :
    exp (F.profile B ne (k+2)-F.profile B ne (k+1)) + ((c (k+1)-c k : ℕ):ℝ) ≤
      exp (F.profile B ne (k+1)-F.profile B ne k) := by
  let P := F.pairLaw B ne h
  let N := F.alternatives B (k := k)
  let δ := c (k+1)-c k
  have symm := symmetric_last_marginal P (F.pair_exchange B ne comp disj h)
  have cap : exp (nats P - nats (push P Prod.fst)) + (δ:ℝ) ≤
      exp (nats (push P Prod.fst) - nats (push P (fun z => z.1.1))) := by
    by_cases hc : 0<δ
    · have reg (z) (pos : 0<(push P Prod.fst).mass z) : (N z).card=δ := by
        rw [show push P Prod.fst = _ from F.pairLaw_fst B ne h] at pos
        exact F.alt_card B ne comp h z.1 z.2 pos
      apply regular_decrement P N hc reg (fun z => F.pair_avoids B ne h z.1.1 z.1.2 z.2) symm
      refine Eq.trans ?_ (badLaw_fst (push P Prod.fst) N hc reg)
      apply symmetric_last_marginal
      intro u x y
      simp only [badLaw]
      have flip : y∈N (u,x) ↔ x∈N (u,y) := F.alt_symm B h u x y
      by_cases adj : y∈N (u,x)
      · rw [if_pos adj,if_pos (flip.mp adj),show push P Prod.fst = _ from F.pairLaw_fst B ne h,
          F.neighbor_row B ne comp disj h u x y adj]
      · simp only [if_neg adj,if_neg (fun h' => adj (flip.mpr h'))]
    · simpa [show δ=0 by omega] using zero_decrement P symm
  dsimp only [P,δ] at cap
  simpa only [F.pairLaw_fst,F.pairLaw_base,F.pair_nats,F.row_nats,←F.profile_eq] using cap

/-- Theorem 4.4 for a nonempty family of good tuples, including finite blocks
in an arbitrary ambient set. -/
theorem theorem4_4 (hd : 0<d) (comp : ∀ S∈B,F.Compatible S)
    (disj : (B:Set (Finset V)).PairwiseDisjoint (fun S => F.tuples S d))
    (ne : (F.family B).Nonempty) {t : ℝ} (ht : (c (d-1):ℝ)≤t)
    (count : ((F.family B).card:ℝ)=∏ i∈range d,(t-c i)) :
    ∏ i∈range (d-1),(t-c i) ≤ ((F.shadow B (Nat.sub_le d 1)).card:ℝ) :=
  shadow_profile_bound c (F.profile B ne) hd (card_pos.mpr ne)
    (card_pos.mpr (ne.image _)) F.c_mono (F.profile_zero B ne) (F.profile_full B ne)
    (F.profile_shadow B ne (Nat.sub_le d 1)) (F.profile_step B comp disj ne) ht count

end
end KKEntropy.Forbidding
