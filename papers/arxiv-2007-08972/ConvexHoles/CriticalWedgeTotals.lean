import ConvexHoles.CriticalWedgeSums
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace ConvexHoles
open Finset
open scoped Classical
noncomputable section

private theorem noDoubleRun_part {w : ℕ → ℕ} {n s k : ℕ}
    (h : NoDoubleRun w n) (end_ : s+k≤n) : NoDoubleRun (fun j => w (s+j)) k := by
  intro i j ij jk wi wj between
  apply h (s+i) (s+j) (by omega) (by omega) wi wj
  intro p a b
  have e : s+(p-s)=p := by omega
  simpa only [e] using between (p-s) (by omega) (by omega)

private theorem tripleIsolation_part {w : ℕ → ℕ} {n s k : ℕ}
    (h : TripleIsolation w n) (end_ : s+k≤n) : TripleIsolation (fun j => w (s+j)) k := by
  intro i j ik jk wi ne le ge
  exact h (s+i) (s+j) (by omega) (by omega) wi (by omega) (by omega) (by omega)

/-- The four-wedge assertion in Claim 21.1 controls both ends of every
subinterval of the active wedges as soon as that list has length four. -/
theorem triple_isolation_of_windows (w : ℕ → ℕ) {n : ℕ} (hn : 4≤n)
    (windows : ∀ s, s+4≤n → ∀ k<4, w (s+k)=3 → (∑ j∈range 4,w (s+j))=3) :
    TripleIsolation w n := by
  intro i j hi hj three ne a b
  let s := min (min i j) (n-4)
  have si : s≤i := (min_le_left ..).trans (min_le_left ..)
  have sj : s≤j := (min_le_left ..).trans (min_le_right ..)
  have sn : s+4≤n := by dsimp [s]; omega
  have ai : i-s<4 := by dsimp [s]; omega
  have aj : j-s<4 := by dsimp [s]; omega
  have win := windows s sn (i-s) ai (by simpa [Nat.add_sub_of_le si] using three)
  have idx : i-s≠j-s := by omega
  have sub : ({i-s,j-s} : Finset ℕ) ⊆ range 4 := by
    intro k hk
    rcases mem_insert.mp hk with a|b
    · simpa [a] using ai
    · simpa [mem_singleton.mp b] using aj
  have bound := sum_le_sum_of_subset_of_nonneg sub
    (f:=fun k => w (s+k)) (fun _ _ _ => Nat.zero_le _)
  rw [sum_insert (by simpa using idx),sum_singleton,Nat.add_sub_of_le si,Nat.add_sub_of_le sj,three,win] at bound
  omega

/-- Final count in Proposition 21. The wedge between the two outer left
vertices is inactive, or is one of the two terminal wedges and is empty. -/
theorem proposition_twenty_one_sum (w : ℕ → ℕ) (a t : ℕ) (ha : 6≤a) (count : t<a)
    (cap : ∀ k<t,w k≤3) (pairs : NoDoubleRun w t) (triples : TripleIsolation w t)
    (empty : t+1<a ∨ w 0=0 ∨ w (t-1)=0) : (∑ k∈range t,w k) < a := by
  by_cases short : t<2
  · interval_cases t <;> simp_all <;> omega
  have len : 2≤t := by omega
  rcases empty with fewer|front|back
  · have := claim_twenty_one_two w t len cap pairs triples
    omega
  by_cases two : t=2
  · subst t
    simpa [Finset.sum_range_succ,front] using (show w 1<a by have := cap 1 (by decide); omega)
  have end_ : 1+(t-1)≤t := by omega
  have bound := claim_twenty_one_two (fun j=>w (1+j)) (t-1) (by omega)
    (fun j hj=>cap (1+j) (by omega)) (noDoubleRun_part pairs end_) (tripleIsolation_part triples end_)
  conv_lhs => rw [show t=1+(t-1) by omega,sum_range_add]
  simp only [sum_range_one,front,zero_add]
  omega
  by_cases two : t=2
  · subst t
    simpa [Finset.sum_range_succ] using (show w 0+w 1<a by
      have b : w 1=0 := back
      have := cap 0 (by decide)
      omega)
  have bound := claim_twenty_one_two w (t-1) (by omega) (fun j hj=>cap j (by omega))
    (by intro i j ij jk wi wj between; exact pairs i j ij (by omega) wi wj between)
    (by intro i j ik jk h ne l r; exact triples i j (by omega) (by omega) h ne l r)
  conv_lhs => rw [show t=(t-1)+1 by omega,sum_range_succ]
  omega

/-- Final count in Proposition 22. The distinguished wedge is the unique
one with at least three points. Claim 22.5 controls a terminal window;
Lemma 18(ii) gives the sharper bounds for two interior windows. -/
theorem proposition_twenty_two_sum (w : ℕ → ℕ) (t a : ℕ) (ha : 6≤a) (active : t<a) (pairs : NoDoubleRun w t)
    (structure_ : ∀ i<t, 3≤w i →
      (∀ k<t, k≠i → w k≤2) ∧
      (i<4 → (∑ k∈range (min 4 t),w k)≤4) ∧
      (t≤i+4 → (∑ k∈range (t-(t-4)),w ((t-4)+k))≤4) ∧
      (4≤i → i+4<t →
        (∑ k∈range 4,w ((i-3)+k))≤3 ∧ (∑ k∈range 4,w (i+k))≤3)) :
    (∑ k∈range t,w k)≤a := by
  by_cases small : ∀ k<t,w k≤2
  · have := wedge_run_sum w t small pairs
    omega
  push_neg at small
  obtain ⟨i,inside,triple⟩ := small
  obtain ⟨others,front,back,middle⟩ := structure_ i inside triple
  have part (s n : ℕ) (sn : s+n≤t) (away : ∀ j<n,s+j≠i) :
      (∑ j∈range n,w (s+j))≤n+1 :=
    wedge_run_sum _ _ (fun j hj => others _ (by omega) (away j hj)) (noDoubleRun_part pairs sn)
  by_cases short : t<4
  · have win := front (by omega)
    rw [min_eq_right (by omega)] at win
    omega
  by_cases left : i<4
  · have win := front left
    rw [min_eq_left (by omega)] at win
    have tail := part 4 (t-4) (by omega) (by omega)
    conv_lhs => rw [show t=4+(t-4) by omega,sum_range_add]
    omega
  by_cases right : t≤i+4
  · have win := back right
    have head := part 0 (t-4) (by omega) (by omega)
    simp only [zero_add] at head
    conv_lhs => rw [show t=(t-4)+(t-(t-4)) by omega,sum_range_add]
    omega
  obtain ⟨midL,midR⟩ := middle (by omega) (by omega)
  have head := part 0 (i-3) (by omega) (by omega)
  simp only [zero_add] at head
  have tail := part (i+4) (t-(i+4)) (by omega) (by omega)
  have midL' : (∑ k∈range 3,w ((i-3)+k))+w i≤3 := by
    simpa only [sum_range_succ _ 3,show i-3+3=i by omega] using midL
  have midR' : w i+(∑ k∈range 3,w ((i+1)+k))≤3 := by
    change (∑ k∈range (1+3),w (i+k))≤3 at midR
    rw [sum_range_add] at midR
    simpa only [sum_range_one,Nat.add_zero,Nat.add_assoc] using midR
  have decomposition : (∑ k∈range t,w k) = (∑ k∈range (i-3),w k) +
      (∑ k∈range 3,w ((i-3)+k)) + w i + (∑ k∈range 3,w ((i+1)+k)) +
      (∑ k∈range (t-(i+4)),w ((i+4)+k)) := by
    conv_lhs => rw [show t=(i+4)+(t-(i+4)) by omega,sum_range_add]
    congr 1
    conv_lhs => rw [show i+4=(i+1)+3 by omega,sum_range_add]
    congr 1
    rw [sum_range_succ]
    congr 1
    conv_lhs => rw [show i=(i-3)+3 by omega,sum_range_add]
  omega

end
end ConvexHoles
