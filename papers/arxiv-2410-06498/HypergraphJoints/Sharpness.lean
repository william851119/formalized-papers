import HypergraphJoints.SharpMultiplicity
import HypergraphJoints.SharpLimit

namespace HypergraphJoints.Sharp
open Finset Filter Real TightJoints.SetTheory.Projected
open scoped Classical Topology
noncomputable section
variable (K : Type*) [Field K] [Infinite K] {d r : ℕ} (H : Pattern d r)
  (hd : 0 < d) {w : H.Edge → ℝ} (hw : H.Covers w)

private def nodesFor (m : ℕ) : Σ e : Fin m ↪ K, Nodes e d :=
  nodes (Fin.valEmbedding.trans (Infinite.natEmbedding K))

/-- The test configurations in the sharpness assertion of Theorem 1.14. -/
def completeArrangement (m : ℕ) : Pattern.Configuration K H (Layer (Fin m) d) (FlatLabel H (Fin m)) :=
  arrangement H (nodesFor (d := d) K m).2 hd

def testRatio (m : ℕ) : ℝ :=
  (∑ D, (completeArrangement K H hd m).multiplicity hw D) /
    ∏ i, (Fintype.card (FlatLabel H (Fin m) i) : ℝ)^H.subtotal w i

theorem testRatio_eq (m : ℕ) : testRatio K H hd hw m =
    (m.choose d : ℝ) * exp (arrangementLog H hw) /
      ∏ i, (m.choose (d-H.dim i) : ℝ)^H.subtotal w i := by
  have localValue (D : Layer (Fin m) d) : (completeArrangement K H hd m).multiplicity hw D =
      exp (arrangementLog H hw) := by
    rw [←exp_log ((completeArrangement K H hd m).multiplicity_pos hw D)]
    exact congrArg exp (logMultiplicity H (nodesFor (d := d) K m).2 hd hw D)
  simp only [testRatio,localValue,sum_const,card_univ,nsmul_eq_mul,FlatLabel,layer_card,Fintype.card_fin]

/-- Complete hyperplane arrangements approach the asserted constant over every infinite field. -/
theorem theorem1_14_sharp (exactCover : ∀ j, H.load w j = 1) :
    Tendsto (testRatio K H hd hw) atTop (𝓝 (H.jointConstant w)) := by
  simpa only [funext (testRatio_eq K H hd hw)] using ratio_limit H hw exactCover

theorem least_constant (exactCover : ∀ j, H.load w j = 1) {B : ℝ}
    (bound : ∀ m, (∑ D, (completeArrangement K H hd m).multiplicity hw D) ≤
      B * ∏ i, (Fintype.card (FlatLabel H (Fin m) i) : ℝ)^H.subtotal w i) : H.jointConstant w ≤ B := by
  apply le_of_tendsto (theorem1_14_sharp K H hd hw exactCover)
  filter_upwards [eventually_ge_atTop d] with m hm
  apply (div_le_iff₀ _).mpr (bound m)
  apply prod_pos
  intro i _
  apply rpow_pos_of_pos
  simp only [FlatLabel,layer_card,Fintype.card_fin,Nat.cast_pos]
  exact Nat.choose_pos ((Nat.sub_le ..).trans hm)

end
end HypergraphJoints.Sharp
