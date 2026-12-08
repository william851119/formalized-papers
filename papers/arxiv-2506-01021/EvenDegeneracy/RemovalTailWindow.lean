import EvenDegeneracy.RemovalTailTheorem
import EvenDegeneracy.SurvivingSide

namespace EvenDegeneracy.OrderedBlocks.Plan
open Finset Random Real UW Asymptotics CliquePowers.Entropy
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [LinearOrder V] (D : OrderedBlocks.Plan V)

def InWindow {s n : ℕ} (b : ℝ) (hs : 0<s) (G : SimpleGraph V) : Prop :=
  ∃ ok : Succeeds (trace G (D.blocks s) hs univ 0 D.targets),
    let S := D.sideRun s hs G ok
    |(S.order.length:ℝ)-n/4|≤window b n ∧ |(S.side.kept.card:ℝ)-n/4|≤window b n

theorem within_terminal {s n : ℕ} {b : ℝ} (hs : 0<s) (G : SimpleGraph V)
    (total : n=D.A.card+D.U.card+D.W.card) (balanced : |(D.U.card:ℝ)-D.W.card|≤1)
    (revealedSize : (D.A.card:ℝ)≤(n:ℝ)^(2*b))
    (within : (D.schedule s hs).Within D.A.card ((n:ℝ)^(3/4:ℝ)) G) :
    D.InWindow (n:=n) b hs G := by
  obtain ⟨ok,tail⟩ := within
  change Succeeds (trace G (D.blocks s) hs univ 0 (D.targets.take D.targets.length)) at ok
  rw [List.take_length] at ok
  let S := D.sideRun s hs G ok
  have count : (helpers ((D.schedule s hs).history D.targets.length G)).length=S.order.length := by
    simp [Schedule.history,schedule,S,sideRun,SideRun.order,SideRun.transcript]
  change |((helpers ((D.schedule s hs).history D.targets.length G)).length:ℝ)-D.targets.length/2|≤_ at tail
  rw [count,show D.targets.length=D.A.card+D.U.card by simp [targets],Nat.cast_add] at tail
  have deleted : S.order.length≤D.W.card := by
    change S.order.length≤S.W.card
    simpa using Fintype.card_le_of_injective S.side.removed S.side.removed.injective
  have win := terminal_window total balanced revealedSize deleted tail
  refine ⟨ok,win.1,?_⟩
  change |(S.side.kept.card:ℝ)-n/4|≤_
  rw [S.kept_card]
  exact win.2

theorem window_probability {p b : ℝ} (hp : 0≤p) (hq : p≤1) {n s : ℕ}
    (size : Fintype.card V=n) (large : 16≤n) (ready : Ready b n) (small : b<1/2)
    (num : s=Asymptotics.blocks b n) (hs : 0<s)
    (total : n=D.A.card+D.U.card+D.W.card) (balanced : |(D.U.card:ℝ)-D.W.card|≤1)
    (revealedSize : (D.A.card:ℝ)≤(n:ℝ)^(2*b)) (bias : 32*(n:ℝ)*rowBias b (pStar p) n≤1)
    (info : SimpleGraph D.A × (↥D.A→Bit) × Bit)
    (init : 0<prob (graphLaw V p hp hq) (fun H=>revealed D.A H=info)) :
    1-runLoss b p n≤prob (partiallyRevealed p hp hq D.A info init) (D.InWindow (n:=n) b hs) := by
  apply (D.single_plan hp hq size large ready small num hs total balanced revealedSize bias info init).trans
  exact prob_mono _ _ _ (fun G ag=>D.within_terminal hs G total balanced revealedSize ag)

theorem window_fixed {s n : ℕ} {b : ℝ} (hs : 0<s) {G H : SimpleGraph V}
    (same : trace G (D.blocks s) hs univ 0 D.targets=trace H (D.blocks s) hs univ 0 D.targets) :
    D.InWindow (n:=n) b hs G ↔ D.InWindow (n:=n) b hs H := by
  have forward (G H : SimpleGraph V)
      (eq : trace G (D.blocks s) hs univ 0 D.targets=trace H (D.blocks s) hs univ 0 D.targets) :
      D.InWindow (n:=n) b hs G → D.InWindow (n:=n) b hs H := by
    rintro ⟨ok,removed,kept⟩
    refine ⟨eq ▸ ok,?_,?_⟩
    · change |((helpers (trace H (D.blocks s) hs univ 0 D.targets)).length:ℝ)-n/4|≤_
      rwa [←eq]
    · let XS := D.sideRun s hs G ok
      let YS := D.sideRun s hs H (eq ▸ ok)
      rw [show (D.sideRun s hs G ok).side.kept.card=XS.W.card-XS.order.length from XS.kept_card] at kept
      change |(YS.side.kept.card:ℝ)-n/4|≤_
      rw [YS.kept_card]
      change |((D.W.card-(helpers (trace H (D.blocks s) hs univ 0 D.targets)).length:ℕ):ℝ)-n/4|≤_
      rwa [←eq]
  exact ⟨forward G H same,forward H G same.symm⟩

end
end EvenDegeneracy.OrderedBlocks.Plan
