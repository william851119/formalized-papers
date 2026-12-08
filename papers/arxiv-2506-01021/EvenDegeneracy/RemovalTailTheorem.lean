import EvenDegeneracy.RemovalTailProbability
import EvenDegeneracy.RemovalTailTransfer
import EvenDegeneracy.RemovalTailPlan
import EvenDegeneracy.AsymptoticsRecurrence

namespace EvenDegeneracy.OrderedBlocks.Plan
open Finset Random Real UW Asymptotics CliquePowers.Entropy
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [LinearOrder V] (D : OrderedBlocks.Plan V)

/-- The finite one-run estimate used with each orientation of the partition in §5.1. -/
theorem single_plan {p b : ℝ} (hp : 0≤p) (hq : p≤1) {n s : ℕ}
    (size : Fintype.card V=n) (large : 16≤n) (ready : Ready b n) (small : b<1/2)
    (num : s=Asymptotics.blocks b n) (hs : 0<s)
    (total : n=D.A.card+D.U.card+D.W.card) (balanced : |(D.U.card:ℝ)-D.W.card|≤1)
    (revealedSize : (D.A.card:ℝ)≤(n:ℝ)^(2*b)) (bias : 32*(n:ℝ)*rowBias b (pStar p) n≤1)
    (info : SimpleGraph D.A × (↥D.A→Bit) × Bit)
    (init : 0<prob (graphLaw V p hp hq) (fun H=>revealed D.A H=info)) :
    1-runLoss b p n≤prob (partiallyRevealed p hp hq D.A info init)
      ((D.schedule s hs).Within D.A.card ((n:ℝ)^(3/4:ℝ))) := by
  let S := D.schedule s hs
  have len : S.targets.length=D.A.card+D.U.card := by simp [S,schedule,targets]
  have side := ready.balanced_side total balanced revealedSize
  have non : 0≤rowBias b (pStar p) n := by unfold rowBias; positivity
  have tiny := (row_probabilities ready.one non le_rfl bias).2.1
  have room : (D.A.card:ℝ)+(S.targets.length-D.A.card:ℕ)/2+(n:ℝ)^(3/4:ℝ)≤n/3 := by
    rw [len,Nat.add_sub_cancel_left]
    have e : (n:ℝ)=D.A.card+D.U.card+D.W.card := by exact_mod_cast total
    have ws := ready.window_small
    unfold window at ws
    linarith [(abs_le.mp balanced).2]
  apply S.single_run _ (by omega) (by omega) large (D.snapshot s hs) (D.snapshot_history hs)
    (mul_nonneg (by norm_num : (0:ℝ)≤2) non) tiny (by positivity) room
  · intro t lt ua G ok live d
    let F := D.makePrefix s hs G t ok
    obtain ⟨covers,aP,disj⟩ := D.principals_spec t
    have hist (H) (eq : D.snapshot s hs t H=D.snapshot s hs t G) : S.history t H=F.tr :=
      D.snapshot_history hs t H G eq
    apply F.transfer_pivot S lt D.A (D.principals t) covers aP hp hq info init _ rfl live hist d
    intro initial positive
    exact F.pivot_bound hp hq size ready small num side (D.reserve_lower s) bias
      D.A (D.principals t) covers aP disj _ (D.new_principal lt ua)
      (D.target_out (List.getElem_mem lt)) initial positive d
  · intro t lt G ok used live
    let F := D.makePrefix s hs G t ok
    obtain ⟨covers,aP,disj⟩ := D.principals_spec t
    have hist (H) (eq : D.snapshot s hs t H=D.snapshot s hs t G) : S.history t H=F.tr :=
      D.snapshot_history hs t H G eq
    apply F.transfer_fail S lt D.A (D.principals t) covers aP hp hq info init _ rfl live hist rfl
    intro initial positive
    exact F.fail_bound hp hq size ready small num side (D.reserve_lower s) bias
      D.A (D.principals t) covers aP disj _ (D.target_out (List.getElem_mem lt))
      (D.upcoming_live lt hs G ok) (D.block_lower s hs _) used initial positive

end
end EvenDegeneracy.OrderedBlocks.Plan
