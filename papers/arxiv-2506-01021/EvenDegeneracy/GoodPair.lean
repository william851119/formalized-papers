import EvenDegeneracy.SurvivingSide
import EvenDegeneracy.Stars.PairedGraph
import EvenDegeneracy.RunAverage
import EvenDegeneracy.SectionFiveSizes

namespace EvenDegeneracy
open Finset Real Random Recurrence Asymptotics UW CliquePowers.Entropy
open scoped Classical
noncomputable section
variable {V Z : Type*} [Fintype V] [LinearOrder V] {s t n : ℕ} {b p α ε : ℝ}

theorem remnant_window (D : SideRun V s) (size : Fintype.card V=n)
    (range : |(D.side.kept.card:ℝ)-n/4|≤window b n) : D.side.kept.card∈sizeWindow n (window b n) := by
  have cap : D.W.card≤n := size ▸ card_le_univ D.W
  exact mem_filter.mpr ⟨mem_range.mpr (by rw [D.kept_card]; omega),range⟩

/-- On each good joint observation, either surviving graph can complete a legal deletion
of the original graph. The close product comparison bounds simultaneous failure. -/
theorem successful_cell (D : SideRun V s) (E : SideRun V t) (hp : 0<p) (hq : p<1) (η : ℕ)
    (G : SimpleGraph V) (P : Law (SimpleGraph V)) (Γ : SimpleGraph V → Z)
    (live : 0<prob P (fun H => Γ H=Γ G)) (loss : ε≤1)
    (startB : D.started=univ) (startC : E.started=univ)
    (coversB : ∀v,v∉D.W → v∈D.targets) (coversC : ∀v,v∉E.W → v∈E.targets)
    (historyB : ∀H,Γ H=Γ G → trace H D.B D.hs D.started 0 D.targets=D.transcript)
    (historyC : ∀H,Γ H=Γ G → trace H E.B E.hs E.started 0 E.targets=E.transcript)
    (eligibleB : ((D.side.exposed η).card:ℝ)≤(D.side.kept.card:ℝ)^(1-2*α))
    (eligibleC : ((E.side.exposed η).card:ℝ)≤(E.side.kept.card:ℝ)^(1-2*α))
    (winB : D.side.kept.card∈sizeWindow n (window b n)) (winC : E.side.kept.card∈sizeWindow n (window b n))
    (close : Close ε (push (condition P (fun H => Γ H=Γ G) live) (Stars.remainingGraphs D.side E.side))
      (independentPair (D.side.comparison η hp hq (Stars.sideBits D.W (encode G)))
        (E.side.comparison η hp hq (Stars.sideBits E.W (encode G))))) :
    (1-ε)*(1-((sizeWindow n (window b n)).sup' (window_nonempty b n) (failure α p hp.le hq.le))^2) ≤
      prob (condition P (fun H => Γ H=Γ G) live) EvenDegenerate := by
  let f := failure α p hp.le hq.le
  let m := (sizeWindow n (window b n)).sup' (window_nonempty b n) f
  have bmax := (Stars.comparison_failure_le D.side η hp hq (Stars.sideBits D.W (encode G)) eligibleB).trans (le_sup' f winB)
  have cmax := (Stars.comparison_failure_le E.side η hp hq (Stars.sideBits E.W (encode G)) eligibleC).trans (le_sup' f winC)
  have bound := one_remnant_succeeds _ _ _ EvenDegenerate EvenDegenerate close loss bmax cmax
  rw [prob_after_push] at bound
  apply bound.trans
  rw [prob_condition,prob_condition]
  apply div_le_div_of_nonneg_right (prob_mono _ _ _ ?_) live.le
  rintro H ⟨good,same⟩
  exact ⟨good.elim (D.finish startB coversB H (historyB H same)) (E.finish startC coversC H (historyC H same)),same⟩

namespace OrderedBlocks.Plan
variable (D : Plan V)

theorem comparison_sizes (G : SimpleGraph V) {b : ℝ} (hp : 0<b) (half : b<1/2)
    (ready : Ready b n) (size : Fintype.card V=n) (num : s=Asymptotics.blocks b n) (hs : 0<s)
    (ok : Succeeds (trace G (D.blocks s) hs univ 0 D.targets)) :
    let S := D.sideRun s hs G ok
    |(S.order.length:ℝ)-n/4|≤window b n → |(S.side.kept.card:ℝ)-n/4|≤window b n →
      s≤S.order.length ∧ 2*Asymptotics.width b n≤S.order.length ∧ Asymptotics.width b n≤(S.side.rightOutside (Asymptotics.width b n)).card ∧
      ((S.side.exposed (Asymptotics.width b n)).card:ℝ)≤(S.side.kept.card:ℝ)^(2*b) := by
  let S := D.sideRun s hs G ok
  dsimp only
  intro removed kept
  have dims := ready.terminal_size removed
  have geo := (ready.region_sizes hp half (m:=D.W.card) (kept:=S.side.kept.card)
      (size ▸ card_le_univ D.W) (ready.terminal_size kept).1).2
  have cap := D.exposed_upper s hs G ok (Asymptotics.width b n)
  have sz : (2*Asymptotics.width b n+1)*(D.W.card/(s+1)+1)=(2*Asymptotics.width b n+1)*(D.W.card/(Asymptotics.blocks b n+1)+1) := by rw [num]
  have upper := geo _ (cap.trans_eq sz)
  refine ⟨num ▸ dims.2.1,dims.2.2.1,?_,upper.2.1⟩
  have sub : S.side.exposed (Asymptotics.width b n)⊆S.side.kept := inter_subset_left
  change Asymptotics.width b n≤(S.side.kept \ S.side.exposed (Asymptotics.width b n)).card
  rw [card_sdiff_of_subset sub]
  exact upper.2.2

end OrderedBlocks.Plan
end
end EvenDegeneracy
