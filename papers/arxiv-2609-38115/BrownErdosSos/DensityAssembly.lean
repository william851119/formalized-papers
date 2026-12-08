import BrownErdosSos.UpperLimits
import BrownErdosSos.FriendlyIteration
import BrownErdosSos.SingleEdgePacking

namespace BrownErdosSos
open Filter
open scoped Topology
noncomputable section

theorem density_converges {r t k : ℕ} (tr : t≤r) {L : ℝ}
    (low : L≤liminf (strictDensity r t k) atTop) (up : limsup (density r t k) atTop≤L) :
    Tendsto (density r t k) atTop (𝓝 L) := by
  have top : atTop.IsBoundedUnder (·≤·) (density r t k) :=
    isBoundedUnder_of_eventually_le (Eventually.of_forall fun n=>density_le r t k n tr)
  have bottom : atTop.IsBoundedUnder (·≥·) (strictDensity r t k) :=
    isBoundedUnder_of_eventually_ge (a:=0) (Eventually.of_forall fun n=>by unfold strictDensity; positivity)
  have above : atTop.IsBoundedUnder (·≥·) (density r t k) :=
    isBoundedUnder_of_eventually_ge (a:=0) (Eventually.of_forall fun n=>by unfold density; positivity)
  exact tendsto_of_le_liminf_of_limsup_le (low.trans (liminf_le_liminf
    (Eventually.of_forall (strictDensity_le r t k)) bottom top.isCoboundedUnder_ge)) up top above

/-- If the friendly-seed ratios approach A from below, their packing
lower bounds give A/t! as a lower bound for the strict extremal density. -/
theorem approximate_friendly_lower {r t k : ℕ} {A : ℝ}
    (seeds : ∀η : ℝ,0<η→FriendlyBound r t k k (A-η))
    (pack : ∀ (V : Type) [Fintype V] (S : Seed V r t),Friendly S k k →
      S.ratio/t.factorial≤liminf (strictDensity r t k) atTop) :
    A/t.factorial≤liminf (strictDensity r t k) atTop := by
  let L := liminf (strictDensity r t k) atTop
  have dpos : (0:ℝ)<t.factorial := by exact_mod_cast Nat.factorial_pos t
  by_contra! smaller
  have gap : 0<A-L*t.factorial := by
    have low := (lt_div_iff₀ dpos).mp smaller
    dsimp only [L]
    linarith
  obtain ⟨V,inst,S,friendly,ratio⟩ := seeds ((A-L*t.factorial)/2) (by linarith)
  have bound := (div_le_iff₀ dpos).mp (pack V S friendly)
  change S.ratio≤L*t.factorial at bound
  linarith

end
end BrownErdosSos
