import EvenDegeneracy.Stars.AdaptiveAtom

namespace EvenDegeneracy.OrderedBlocks.Plan
open Finset Random UW Stars CliquePowers.Entropy Filter Real
open scoped Classical Topology
noncomputable section

/-- Proposition 5.5, with Γ from the two actual sorted removal procedures.
The hypotheses on the sizes are precisely those used for the two rectangles. -/
theorem proposition5_5 {p : ℝ} (hp : 0<p) (hq : p<1) :
    ∀ᶠ η : ℕ in atTop, ∀ (V : Type*) [Fintype V] [LinearOrder V] (D : Plan V) {s : ℕ}
      (hs : 0<s) (G : SimpleGraph V) (ok : Succeeds ((D.experiment hs).run G))
      (op : Succeeds ((D.opposite.experiment hs).run G)),
      let B := D.opposite.sideRun s hs G op
      let C := D.sideRun s hs G ok
      let P := graphLaw V p hp.le hq.le
      let Q := atValue P (revealed D.A) G (graphLaw_positive hp hq G)
      s≤B.order.length → s≤C.order.length → 2*η≤B.order.length → 2*η≤C.order.length →
      η≤(B.side.rightOutside η).card → η≤(C.side.rightOutside η).card →
      (Fintype.card V:ℝ)≤exp ((η:ℝ)*(pStar p)^2/10) →
      Close (8*exp (-(η:ℝ)*(pStar p)^2/30))
        (push (atValue Q (D.gamma hs η) G (atValue_live P (revealed D.A) G (graphLaw_positive hp hq G)))
          (remainingGraphs B.side C.side))
        (independentPair (B.side.comparison η hp hq (sideBits D.U (encode G)))
          (C.side.comparison η hp hq (sideBits D.W (encode G)))) := by
  filter_upwards [proposition5_5_on_fiber hp hq] with η bound V _ _ D s hs G ok op
  dsimp only
  intro bn cm bt ct bw cw cap
  let B := (D.opposite.sideRun s hs G op).side
  let C := (D.sideRun s hs G ok).side
  apply bound V D.A D.U D.W D.uw D.au D.aw B C bn cm bt ct bw cw cap (D.gamma hs η) G
  intro H
  exact eq_comm.trans ((D.gamma_fixed_iff hs η G H ok op).trans eq_comm)

end
end EvenDegeneracy.OrderedBlocks.Plan
