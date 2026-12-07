import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.IntervalCases

namespace ConvexHoles
open Finset
open scoped Classical
noncomputable section

/-- In the wedge-count sequence, a double is still unmatched after n
entries exactly when only singletons follow it in the processed interval. -/
private def openDouble (w : ℕ → ℕ) (n : ℕ) : Prop :=
  ∃ i<n, w i=2 ∧ ∀ j, i<j → j<n → w j=1

/-- Counting part of Aichholzer et al., Corollary 13. The geometric
exclusion in Lemma 12 forbids two double wedges separated only by singles. -/
theorem wedge_run_sum (w : ℕ → ℕ) (l : ℕ) (bounded : ∀ k<l, w k≤2)
    (exclusion : ∀ i j, i<j → j<l → w i=2 → w j=2 →
      (∀ k, i<k → k<j → w k=1) → False) : (∑ k ∈ range l,w k)≤l+1 := by
  have stronger (n : ℕ) (hn : n≤l) :
      (∑ k ∈ range n,w k)≤n+(if openDouble w n then 1 else 0) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have bound := bounded n (by omega)
      have old := ih (by omega)
      rw [sum_range_succ]
      interval_cases h : w n
      · have shut : ¬openDouble w (n+1) := by
          rintro ⟨i,hi,two,last⟩
          by_cases e : i=n
          · simp_all
          · have := last n (by omega) (by omega)
            omega
        rw [if_neg shut]
        split at old <;> omega
      · have keep : openDouble w (n+1) ↔ openDouble w n := by
          constructor
          · rintro ⟨i,hi,two,last⟩
            have lt : i<n := by
              by_contra! neg
              have e : i=n := by omega
              rw [e,h] at two
              contradiction
            exact ⟨i,lt,two,fun j a b => last j a (by omega)⟩
          · rintro ⟨i,hi,two,last⟩
            refine ⟨i,by omega,two,fun j a b => ?_⟩
            by_cases e : j=n
            · simpa [e] using h
            · exact last j a (by omega)
        rw [if_congr keep rfl rfl]
        omega
      · have shut : ¬openDouble w n := by
          rintro ⟨i,hi,two,last⟩
          exact exclusion i n hi (by omega) two h last
        have ready : openDouble w (n+1) := ⟨n,by omega,h,by omega⟩
        rw [if_pos ready]
        rw [if_neg shut] at old
        omega
  have h := stronger l le_rfl
  split at h <;> omega

end
end ConvexHoles
