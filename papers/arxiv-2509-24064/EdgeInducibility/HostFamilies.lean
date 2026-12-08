import EdgeInducibility.GeneralBounds
import EdgeInducibility.DensityScale
import Mathlib.Data.Fintype.CardEmbedding

namespace EdgeInducibility
open Finset SimpleGraph Real Filter
open scoped Classical Topology
noncomputable section
variable {V W : Type*} [Fintype V] [Fintype W]

theorem normalized_le_one (G : SimpleGraph V) (noIsolates : ∀ v,∃ u,G.Adj v u) (m : ℕ) :
    (aut G:ℝ)*edgeExtremum G m/(2*(m:ℝ))^(fractionalNumber G)≤1 := by
  have h := lemma2_8_upper G noIsolates m
  have pos : (0:ℝ)<aut G := Nat.cast_pos.mpr (aut_pos G)
  exact div_le_one_of_le₀ (by simpa only [mul_comm] using (le_div_iff₀ pos).mp h) (by positivity)

theorem host_lower (G : SimpleGraph V) (H : SimpleGraph W) (noIsolates : ∀ v,∃ u,G.Adj v u) :
    (labelled G H:ℝ) ≤ (aut G:ℝ)*edgeExtremum G H.edgeFinset.card := by
  rw [labelled_eq,Nat.cast_mul,mul_comm]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (copies_le_edgeExtremum G H noIsolates)) (Nat.cast_nonneg _)

/-- A family of host graphs with unbounded edge counts may be used along
a subsequence of the edge-inducibility limit superior. -/
theorem host_sequence_lower (G : SimpleGraph V) (noIsolates : ∀ v,∃ u,G.Adj v u)
    (m : ℕ → ℕ) (large : Tendsto m atTop atTop) (x : ℕ → ℝ) {L : ℝ} (lim : Tendsto x atTop (𝓝 L))
    (bound : ∀ᶠ t in atTop,x t≤(aut G:ℝ)*edgeExtremum G (m t)/(2*(m t:ℝ))^(fractionalNumber G)) :
    L≤edgeInducibility G := by
  apply le_limsup_of_le (isBoundedUnder_of_eventually_le (Eventually.of_forall (normalized_le_one G noIsolates)))
  intro b hb
  apply le_of_tendsto lim
  filter_upwards [bound,large.eventually hb] with n lo hi
  exact lo.trans hi

theorem descFactorial_ratio (k : ℕ) : Tendsto (fun n : ℕ => (n.descFactorial k:ℝ)/(n:ℝ)^k)
    atTop (𝓝 1) := by
  have lim := (choose_ratio_limit k).const_mul (k.factorial:ℝ)
  simpa [Nat.descFactorial_eq_factorial_mul_choose,mul_div_assoc,(Nat.cast_ne_zero.mpr k.factorial_ne_zero : (k.factorial:ℝ)≠0)] using lim

end
end EdgeInducibility
