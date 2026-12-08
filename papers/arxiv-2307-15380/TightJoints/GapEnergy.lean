import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecificLimits.Basic

namespace TightJoints.GapEnergy
open Finset Filter
open scoped Topology
noncomputable section
variable {S : Type*} [Fintype S]

/-- The sum of squared distances to the common mean used in Lemma 3.13. -/
def energy (f : S → ℝ) (mean : ℝ) := ∑ s, (f s - mean)^2

private theorem recenter (f : S → ℝ) (a b : ℝ) :
    energy f a = energy f b + 2*(b-a)*(∑ s, f s)+(Fintype.card S:ℝ)*(a^2-b^2) := by
  have eq (s : S) : (f s-a)^2=(f s-b)^2 + (2*(b-a))*f s +(a^2-b^2) := by ring
  simp only [energy,eq,sum_add_distrib,←mul_sum,sum_const,card_univ,nsmul_eq_mul]

/-- Moving the upper group down and the lower group up to their first contact
decreases the variance by at least half the squared separating gap. -/
theorem decrease (f g : S → ℝ) (U : Finset S) (a b : S) (mean cut δ : ℝ)
    (same : ∑ s, f s = ∑ s, g s)
    (down : ∀ s∈U, cut ≤ g s ∧ g s ≤ f s)
    (up : ∀ s∉U, f s ≤ g s ∧ g s ≤ cut)
    (ha : a ∈ U) (hb : b ∉ U)
    (meetA : g a = cut) (meetB : g b = cut)
    (gap : 0 ≤ δ) (sep : δ ≤ f a - f b) :
    energy g mean + δ^2/2 ≤ energy f mean := by
  classical
  let loss (s : S) := (f s-cut)^2-(g s-cut)^2
  have pos (s : S) : 0 ≤ loss s := by
    dsimp [loss]
    by_cases mem : s∈U
    · obtain ⟨lo,le⟩ := down s mem
      nlinarith [mul_nonneg (sub_nonneg.mpr le) (show 0≤(f s-cut)+(g s-cut) by linarith)]
    · obtain ⟨le,hi⟩ := up s mem
      nlinarith [mul_nonneg (sub_nonneg.mpr le) (show 0≤(cut-f s)+(cut-g s) by linarith)]
  have ab : a≠b := fun h => hb (h ▸ ha)
  have portion := sum_le_sum_of_subset_of_nonneg (f:=loss) (subset_univ ({a,b}:Finset S))
    (fun s _ _ => pos s)
  simp only [sum_insert (notMem_singleton.mpr ab),sum_singleton] at portion
  have dif := mul_nonneg (sub_nonneg.mpr sep) (show 0≤f a-f b+δ by linarith)
  have lower : δ^2/2 ≤ loss a + loss b := by
    dsimp only [loss]
    rw [meetA,meetB]
    nlinarith [sq_nonneg (f a + f b - 2*cut)]
  have le := lower.trans portion
  simp only [loss,sum_sub_distrib] at le
  change δ^2/2 ≤ energy f cut - energy g cut at le
  rw [recenter f mean cut,recenter g mean cut,same]
  linarith

end
end TightJoints.GapEnergy
