import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Ring.Nat

namespace EmptyBoxes
open Finset

/-- One indexed counter update per tag. A point on the upper face can
produce tag k and is discarded. -/
def incrementBin {k : ℕ} (bins : Vector ℕ k) (j : ℕ) : Vector ℕ k :=
  if h : j<k then bins.set j (bins[j]+1) else bins

theorem tally_correct {k : ℕ} (tags : List ℕ) (bins : Vector ℕ k) (i : Fin k) :
    (tags.foldl incrementBin bins)[i.val]=bins[i.val]+tags.count i.val := by
  induction tags generalizing bins with
  | nil => simp
  | cons j tags ih =>
    rw [List.foldl_cons,ih,List.count_cons]
    by_cases same : j=i.val
    · subst j; simp [incrementBin,i.isLt]; omega
    · by_cases inBounds : j<k
      · simp [incrementBin,inBounds,same]
      · simp [incrementBin,inBounds,same]

/-- A bounded scan returns the first eligible bin and counts the
number of array entries examined. -/
def scanBins {k : ℕ} (bins : Vector ℕ k) (b : ℕ) :
    List (Fin k) → Option (Fin k) × ℕ
  | [] => (none,0)
  | i::is => if bins[i.val]≤b then (some i,1) else
      let (answer,work) := scanBins bins b is
      (answer,work+1)

theorem scanBins_spec {k : ℕ} (bins : Vector ℕ k) (b : ℕ) (is : List (Fin k)) :
    (scanBins bins b is).1=is.find? (fun i => bins[i.val]≤b) ∧
      (scanBins bins b is).2≤is.length := by
  induction is with
  | nil => simp [scanBins]
  | cons i is ih =>
    by_cases hit : bins[i.val]≤b <;> simp [scanBins,hit,ih.1,ih.2]

private theorem count_up_to (tags : List ℕ) (k : ℕ) : ∑ j∈range k,tags.count j≤tags.length := by
  classical
  let S := range k ∩ tags.toFinset
  have eq : ∑ j∈S,tags.count j=∑ j∈range k,tags.count j := by
    apply sum_subset inter_subset_left
    intro j hj no
    have : j∉tags := fun h => no (mem_inter.mpr ⟨hj,List.mem_toFinset.mpr h⟩)
    simpa using List.count_eq_zero.mpr this
  rw [←eq,←List.sum_toFinset_count_eq_length tags]
  exact sum_le_sum_of_subset_of_nonneg inter_subset_right (fun _ _ _ => Nat.zero_le _)

def chooseSlab (k b : ℕ) (tags : List ℕ) : Option (Fin k) × ℕ :=
  scanBins (tags.foldl incrementBin (Vector.replicate k 0)) b (List.finRange k)

/-- A successful scan, even when the input list contains duplicate
points. Its histogram counts occurrences rather than distinct values. -/
theorem chooseSlab_correct (k b : ℕ) (tags : List ℕ) (cap : tags.length<k*(b+1)) :
    ∃ j : Fin k, (chooseSlab k b tags).1=some j ∧ tags.count j.val≤b ∧
      (chooseSlab k b tags).2≤k := by
  let bins := tags.foldl incrementBin (Vector.replicate k 0)
  have count (i : Fin k) : bins[i.val]=tags.count i.val := by
    simpa [bins] using tally_correct tags (Vector.replicate k 0) i
  have spec := scanBins_spec bins b (List.finRange k)
  have work : (chooseSlab k b tags).2≤k := by simpa [chooseSlab,bins] using spec.2
  have good : ∃ i : Fin k, bins[i.val]≤b := by
    by_contra! all
    have h := sum_le_sum (s:=range k) (f:=fun _ => b+1) (g:=tags.count) (fun i m => by
      let t : Fin k := ⟨i,mem_range.mp m⟩
      have hi := all t
      rw [count] at hi
      exact hi)
    simp only [sum_const,card_range,nsmul_eq_mul] at h
    exact (not_le.mpr cap) (h.trans (count_up_to tags k))
  cases result : (chooseSlab k b tags).1 with
  | none =>
    change (scanBins bins b (List.finRange k)).1=none at result
    rw [spec.1,List.find?_eq_none] at result
    obtain ⟨i,hi⟩ := good
    simpa [hi] using result i (List.mem_finRange i)
  | some j =>
    refine ⟨j,rfl,?_,work⟩
    change (scanBins bins b (List.finRange k)).1=some j at result
    rw [spec.1] at result
    simpa [count] using List.find?_some result

end EmptyBoxes
