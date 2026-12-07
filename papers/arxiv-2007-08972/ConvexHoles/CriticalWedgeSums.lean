import ConvexHoles.WedgeRuns

namespace ConvexHoles
open Finset
open scoped Classical
noncomputable section

/-- Lemma 12's exclusion for an interval of angular wedge multiplicities. -/
def NoDoubleRun (w : ℕ → ℕ) (n : ℕ) : Prop :=
  ∀ i j, i<j → j<n → w i=2 → w j=2 → (∀ k,i<k → k<j → w k=1) → False

/-- In any four consecutive wedges containing a triple, the other wedges
are empty. The interval form applies to truncated intervals at either end. -/
def TripleIsolation (w : ℕ → ℕ) (n : ℕ) : Prop :=
  ∀ i j, i<n → j<n → w i=3 → i≠j → i≤j+3 → j≤i+3 → w j=0

private def allowance (n : ℕ) : ℕ := if n=0 then 0 else if n=1 then 2 else 1

private theorem wedge_interval_bound (n : ℕ) (w : ℕ → ℕ) (cap : ∀ k<n,w k≤3)
    (pairs : NoDoubleRun w n) (triples : TripleIsolation w n) :
    (∑ k ∈ range n,w k) ≤ n+allowance n := by
  induction n using Nat.strong_induction_on generalizing w with
  | h n ih =>
    by_cases short : n<2
    · interval_cases n <;> simp_all [allowance]
    by_cases small : ∀ k<n,w k≤2
    · simpa [allowance,show n≠0 by omega,show n≠1 by omega] using wedge_run_sum w n small pairs
    push_neg at small
    obtain ⟨i,inside,big⟩ := small
    have three : w i=3 := by have := cap i inside; omega
    let a := i-3
    let b := min n (i+4)
    have ai : a≤i := by dsimp [a]; omega
    have ib : i<b := by dsimp [b]; omega
    have bn : b≤n := min_le_left ..
    have middle : (∑ k∈range (b-a),w (a+k))=3 := by
      rw [Finset.sum_eq_single (i-a)]
      · simpa [Nat.add_sub_of_le ai] using three
      · intro k hk ne
        have limit := mem_range.mp hk
        apply triples i (a+k) inside (by omega) three (by omega)
        · dsimp [a]; omega
        · dsimp [b] at limit; omega
      · intro notIn
        exact (notIn (mem_range.mpr (by omega))).elim
    have part (s k : ℕ) (nk : k<n) (end_ : s+k≤n) :
        (∑ j ∈ range k,w (s+j)) ≤ k+allowance k := by
      apply ih k nk
      · intro j hj
        exact cap _ (by omega)
      · intro i j ij jk ti tj mid
        apply pairs (s+i) (s+j) (by omega) (by omega) ti tj
        intro p lower upper
        have eq : p=s+(p-s) := by omega
        exact eq ▸ mid (p-s) (by omega) (by omega)
      · intro i j ik jk three ne near far
        exact triples (s+i) (s+j) (by omega) (by omega) three (by omega) (by omega) (by omega)
    have left := part 0 a (by omega) (by omega)
    simp only [zero_add] at left
    have right := part b (n-b) (by omega) (by omega)
    have decomp : (∑ k∈range n,w k) =
        (∑ k∈range a,w k) + (∑ k∈range (b-a),w (a+k)) + (∑ k∈range (n-b),w (b+k)) := by
      conv_lhs => rw [show n=b+(n-b) by omega,sum_range_add]
      congr 1
      conv_lhs => rw [show b=a+(b-a) by omega,sum_range_add]
    rw [decomp,middle]
    dsimp [a,b,allowance] at left right ⊢
    split_ifs at * <;> omega

/-- Claim 21.2. The lower bound on interval length is essential for an
interval consisting solely of a triple. -/
theorem claim_twenty_one_two (w : ℕ → ℕ) (n : ℕ) (len : 2≤n)
    (cap : ∀ k<n,w k≤3) (pairs : NoDoubleRun w n) (triples : TripleIsolation w n) :
    (∑ k∈range n,w k) ≤ n+1 := by
  simpa [allowance,show n≠0 by omega,show n≠1 by omega] using wedge_interval_bound n w cap pairs triples

end
end ConvexHoles
