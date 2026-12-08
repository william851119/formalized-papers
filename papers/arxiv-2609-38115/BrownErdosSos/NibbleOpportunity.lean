import BrownErdosSos.NibbleBranches
import BrownErdosSos.NibbleProduct

namespace BrownErdosSos.Nibble
open Finset
open scoped Classical
noncomputable section
variable {X I : Type*} [Fintype X]

/-- Eligibility just before testing the candidate's damping coin. -/
def opportunity (H : Factors X I) (q : ℕ) (r : X) (w : Finset (Coin X)) :=
  r∈H.edges ∧ r∉roll H w q ∧ r∈heads w false q ∧ H.protect r (roll H w q ∪ heads w false q)

private def freshBid (q : ℕ) (r : X) (w : Finset (Coin X)) :=
  ¬ever w q r ∧ r∈heads w false q

omit [Fintype X] in
private theorem fresh_reads (q : ℕ) (r : X) : Reads (sites (q+1) {r}) (freshBid q r) := by
  have old := (ever_reads q r).mono (sites_mono (Nat.le_succ q) Subset.rfl)
  have now := (heads_reads false q r).mono (singleton_subset_iff.mpr
    ((mem_sites ..).mpr ⟨Nat.lt_succ_self q,mem_singleton_self r⟩))
  exact fun w v eq=>and_congr (not_congr (old w v eq)) (now w v eq)

private theorem fresh_prob (Ω : Coins X) {q : ℕ} (time : q<Ω.horizon) (r : X) :
    Ω.Pr (freshBid q r)=(1-Ω.Pr (fun w=>ever w q r))*Ω.bid := by
  have read : Reads (sites q {r}) (fun w=>¬ever w q r) := fun w v eq=>not_congr (ever_reads q r w v eq)
  have cur : {(q,false,r)}⊆Ω.space := singleton_subset_iff.mpr ((mem_sites ..).mpr ⟨time,mem_univ _⟩)
  have dis : Disjoint (sites q {r}) {(q,false,r)} := by simp
  have h := prob_pair Ω.rate (sites_mono time.le (subset_univ _)) cur dis _ _ read (heads_reads false q r)
  change Ω.Pr (freshBid q r) = Ω.Pr (fun w=>¬ever w q r)*Ω.Pr (fun w=>r∈heads w false q) at h
  rw [h,Ω.head_probability time,Ω.bids]
  simp only [Coins.Pr,prob_complement]

set_option maxHeartbeats 550000 in
theorem opportunity_bound (H : Factors X I) (Ω : Coins X) {r : X} (hr : r∈H.edges) {q T : ℕ}
    (time : q<Ω.horizon) (qt : q≤T) (sep : H.separated T) :
    (1-Ω.Pr (fun w=>ever w q r))*Ω.bid*(∏i∈H.incident r,Ω.Pr (safe H r q i))≤Ω.Pr (opportunity H q r) := by
  letI : DecidableEq (Coin X) := fun a b=>Classical.propDecidable (a=b)
  let U (i : I) := sites (q+1) ((H.cut r).ball q ((H.scope i).erase r))
  let B (w : Finset (Coin X)) := ∀i∈H.incident r,safe H r q i w
  have sub : (H.incident r).biUnion U ⊆ Ω.space := by
    intro c h
    obtain ⟨_,_,hc⟩ := mem_biUnion.mp h
    exact sites_mono time (subset_univ _) hc
  have dis : Disjoint (sites (q+1) {r}) ((H.incident r).biUnion U) := by
    rw [Finset.disjoint_left]
    rintro ⟨s,b,x⟩ ha h
    obtain rfl := mem_singleton.mp ((mem_sites ..).mp ha).2
    obtain ⟨i,_,mem⟩ := mem_biUnion.mp h
    exact H.cut_ball_off x q (notMem_erase x _) ((mem_sites ..).mp mem).2
  have br : Reads ((H.incident r).biUnion U) B := by
    exact Reads.all (H.incident r) U (safe H r q) (fun i _=>safe_reads H q r i)
  have eq := prob_pair Ω.rate (sites_mono time (subset_univ _)) sub dis (freshBid q r) B (fresh_reads q r) br
  change Ω.Pr (fun w=>freshBid q r w ∧ B w)=Ω.Pr (freshBid q r)*Ω.Pr B at eq
  rw [fresh_prob Ω time,show Ω.Pr B=_ from incident_independence H Ω hr time qt sep] at eq
  rw [←eq]
  apply prob_mono (fun c _=>Ω.valid c)
  intro w _ event
  obtain ⟨⟨off,now⟩,all⟩ := event
  refine ⟨hr,?_,now,?_⟩
  · intro old
    exact off (H.proposal_needed _ _ q r old)
  · intro i hi ri
    have h := all i (mem_filter.mpr ⟨hi,ri⟩)
    simpa only [safe,roll_cut_off H q r off] using h

end
end BrownErdosSos.Nibble
