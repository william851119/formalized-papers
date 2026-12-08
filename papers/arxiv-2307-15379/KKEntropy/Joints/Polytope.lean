import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith

namespace KKEntropy.Joints
open MeasureTheory Set Finset
noncomputable section
variable {d : ℕ}

/-- The truncated polytope S of Section 3.2, in the paper's original coordinates. -/
def S (β : Fin d → ℝ) (r : ℝ) : Set (Fin d → ℝ) := {a |
  (∀ i, 0≤a i) ∧ (∑ i, a i)≤r ∧ ∀ i, a i+β i*((∑ j, a j)-a i)≤β i}

def polyVolume (β : Fin d → ℝ) (r : ℝ) : ℝ := volume.real (S β r)

theorem isClosed_S (β : Fin d → ℝ) (r : ℝ) : IsClosed (S β r) := by
  have hsum : Continuous (fun a : Fin d → ℝ => ∑ i, a i) := by fun_prop
  change IsClosed ({a : Fin d → ℝ | ∀ i, 0≤a i} ∩
    ({a | (∑ i, a i)≤r} ∩ {a | ∀ i, a i+β i*((∑ j, a j)-a i)≤β i}))
  rw [setOf_forall,setOf_forall]
  exact (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
    ((isClosed_le hsum continuous_const).inter
      (isClosed_iInter fun i => isClosed_le (by fun_prop) continuous_const))

theorem S_subset_box (β : Fin d → ℝ) (r : ℝ) :
    S β r ⊆ Set.Icc 0 (fun _ => r) := by
  intro a ha
  refine ⟨ha.1,fun i => le_trans ?_ ha.2.1⟩
  exact single_le_sum (fun j _ => ha.1 j) (mem_univ i)

theorem isCompact_S (β : Fin d → ℝ) (r : ℝ) : IsCompact (S β r) :=
  isCompact_Icc.of_isClosed_subset (isClosed_S β r) (S_subset_box β r)

theorem volume_S_ne_top (β : Fin d → ℝ) (r : ℝ) : volume (S β r)≠⊤ :=
  (isCompact_S β r).measure_ne_top

theorem polyVolume_nonneg (β : Fin d → ℝ) (r : ℝ) : 0≤polyVolume β r := measureReal_nonneg

/-- A nonpositive parameter forces its coordinate to vanish on the polytope. -/
theorem volume_zero_of_nonpos {β : Fin d → ℝ} {i : Fin d} (nonpos : β i≤0) :
    volume (S β 1)=0 := by
  apply measure_mono_null (t := {x : Fin d → ℝ | x i=0})
  · intro x hx
    have tail : (∑ j, x j)-x i≤1 := by linarith [hx.2.1,hx.1 i]
    have h := mul_le_mul_of_nonpos_left tail nonpos
    exact le_antisymm (by linarith [hx.2.2 i]) (hx.1 i)
  · exact Measure.pi_hyperplane (fun _ : Fin d => (volume : Measure ℝ)) i 0

theorem polyVolume_zero_of_nonpos {β : Fin d → ℝ} {i : Fin d} (h : β i≤0) :
    polyVolume β 1=0 := by simp [polyVolume,measureReal_def,volume_zero_of_nonpos h]

end
end KKEntropy.Joints
