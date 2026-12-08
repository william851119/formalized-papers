import TightJoints.Curves.Volume
import TightJoints.Curves.Stages
import TightJoints.RecordedTests

namespace TightJoints.Curves
open Filter Finset KKEntropy.Joints MeasureTheory Metric Kakeya
open scoped Classical Topology
noncomputable section
variable {K P L : Type*} [Field K] [Fintype P] {d : ℕ} (C : TightJoints.Curves.Configuration K P L d)

namespace Timestamp

def ofPriority {n : ℕ} {z : P → ℝ} (positive : ∀ p, 0<z p) (o : P → ℕ) (ho : Function.Injective o) :
    Timestamp P n where
  time := TightJoints.timestamp positive ho
  increasing := stage_increasing positive o

end Timestamp
namespace Configuration

/-- Section 5's printed beta formula with the signed difference between
the number of marked points and the actual degree of the curve. -/
def printedBeta (z : P → ℝ) (p : P) (i : Fin d) : ℝ :=
  let l := C.pick p i
  1 - (((C.curvePoints l).card:ℝ) - (C.curve l).degree)*z p / ∑ q∈C.curvePoints l,z q

private theorem coordinate_redundant {a v B : ℝ} (nonneg : 0≤a) (unit : v≤1) (large : 1≤B) :
    a+B*(v-a)≤B := by
  nlinarith [mul_nonneg (sub_nonneg.mpr large) nonneg,
    mul_nonneg (sub_nonneg.mpr unit) (zero_le_one.trans large)]

theorem beta_region (z : P → ℝ) (positive : ∀ p, 0<z p) (p : P) {t : ℝ} (cutoff : t≤1) :
    S (C.beta z p) t=S (C.printedBeta z p) t := by
  let U (i : Fin d) := C.curvePoints (C.pick p i)
  let D (i : Fin d) := (C.curve (C.pick p i)).degree
  have either (i : Fin d) : C.beta z p i=C.printedBeta z p i ∨
      1≤C.beta z p i ∧ 1≤C.printedBeta z p i := by
    by_cases le : D i ≤ (U i).card
    · left
      change 1-(((U i).card-min (D i) (U i).card : ℕ):ℝ)*z p / _ =
        1-(((U i).card:ℝ)-(D i:ℝ))*z p / _
      rw [min_eq_left le,Nat.cast_sub le]
    · right
      have l : (U i).card≤D i := Nat.le_of_lt (lt_of_not_ge le)
      have lr : ((U i).card:ℝ)≤D i := Nat.cast_le.mpr l
      have factor : (((U i).card:ℝ)-(D i:ℝ))*z p / ∑ q∈U i,z q ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr lr) (positive p).le)
          (C.sum_weight_pos z positive p i).le
      refine ⟨?_,by change 1 ≤ 1-(((U i).card:ℝ)-(D i:ℝ))*z p / ∑ q∈U i,z q; linarith only [factor]⟩
      change 1 ≤ 1-(((U i).card-min (D i) (U i).card:ℕ):ℝ)*z p / _
      simp [min_eq_right l]
  ext a
  constructor
  · intro h
    refine ⟨h.1,h.2.1,fun i => ?_⟩
    rcases either i with eq|large
    · simpa only [← eq] using h.2.2 i
    · exact coordinate_redundant (h.1 i) (h.2.1.trans cutoff) large.2
  · intro h
    refine ⟨h.1,h.2.1,fun i => ?_⟩
    rcases either i with eq|large
    · simpa only [eq] using h.2.2 i
    · exact coordinate_redundant (h.1 i) (h.2.1.trans cutoff) large.1

theorem weighted_subset {n : ℕ} (z : P → ℝ) (positive : ∀ p,0<z p) (o : P → ℕ) (ho : Function.Injective o)
    (p : P) (t : ℕ) : C.timedTests (n := n) (Timestamp.ofPriority positive o ho) t p ⊆ C.tests n z p := by
  intro a h
  obtain ⟨deg,k,sz,_,bound⟩ := mem_filter.mp h
  refine mem_filter.mpr ⟨deg, fun i => (sum_le_sum fun q _ => ?_).trans (bound i)⟩
  change previous n (z q) (priority n (z p) a.degree) ≤ visits n z o (stage z o (p,k)) q
  rw [← sz]
  exact previous_le_recorded positive o (p,k) q

/-- The one-sided replacement for Lemma 5.4. It applies to the actual
timestamp, with any tie ordering and any choice of terminating times. -/
theorem lemma5_4_upper (z : P → ℝ) (positive : ∀ p,0<z p) (o : P → ℕ) (ho : Function.Injective o)
    (p : P) (t : ℕ→ℕ) (ε : ℝ) (ep : 0<ε) : ∀ᶠ n : ℕ in atTop,
    ((C.timedTests (n := n) (Timestamp.ofPriority positive o ho) (t n) p).card:ℝ)*(1/(n:ℝ))^d ≤
    polyVolume (C.printedBeta z p) 1 + ε := by
  let E := S (C.printedBeta z p) 1
  have close := (tendsto_grid_volume (isCompact_S (C.printedBeta z p) 1)).eventually_lt_const
    (lt_add_of_pos_right (volume.real E) ep)
  filter_upwards [eventually_gt_atTop (0:ℕ),close] with n hn near
  apply le_trans ?_ near.le
  apply count_grid_le hn _ (isCompact_S ..)
  intro a ha
  rw [← C.beta_region z positive p le_rfl]
  exact C.normalized_mem hn z positive p ((C.weighted_subset z positive o ho p (t n)) ha)

/-- Corollary 5.5 with precisely the beta parameters printed in the paper. -/
theorem corollary5_5_printed [Nonempty P] (z : P → ℝ) (positive : ∀ p,0<z p) :
    1/(d.factorial:ℝ) ≤ ∑ p, polyVolume (C.printedBeta z p) 1 := by
  simpa only [polyVolume,C.beta_region z positive _ (le_refl 1)] using C.corollary5_5 z positive

end Configuration
end
end TightJoints.Curves
