import NearlyEven.RecursionSetup
import NearlyEven.ScanBlock
import NearlyEven.ChildSlice
import NearlyEven.ChildDepends
import NearlyEven.OrderLast

namespace NearlyEven
open Finset Filter Real EvenDegeneracy.Random CliquePowers.Entropy
open scoped Classical
noncomputable section

private theorem partition_recursion {p : ℝ} {V : Type} [Fintype V] [LinearOrder V]
    {s m b : ℕ} (bp : 0<b) (mp : 0<m) (J : Instance V p (s+b*m))
    (D : BlockPartition J.B s b m) (last : ∀u∉D.A,∀v∈D.A,u<v)
    (ground : s≤m^2) (large : ((s:ℝ)+1)^(2*⌈sqrt (s:ℝ)⌉₊+1)≤exp ((m:ℝ)^(3/4:ℝ)))
    (scan : ∀ (O A : Finset V),A.card=s → A⊆J.B → O⊆J.B → (∀u∈J.X∪O,∀v∈A,u<v) →
      prob J.law (Scan.badScan J O A)≤exp ((↑(s+b*m):ℝ)^(3/4:ℝ))*
        ((↑(s+b*m):ℝ)^2+↑(s+b*m))^2*(1-min p (1-p))^((s:ℝ)/2))
    (union : ∀b' s' : ℕ,b'≤s+b*m → (b':ℝ)*exp ((↑(s+b*m):ℝ)^(3/4:ℝ))*
      ((↑(s+b*m):ℝ)^2+↑(s+b*m))^2*(1-min p (1-p))^((s':ℝ)/2)≤Scalar.error (min p (1-p)) (s+b*m) s') :
    J.failureProbability≤failureRate p m^b+Scalar.error (min p (1-p)) (s+b*m) s ∧
      (1-failureRate p m)*(1-Scalar.error (min p (1-p)) (s+b*m) s)≤1-J.failureProbability := by
  let W (i : Fin b) := D.spec ground large i
  let T (i : Fin b) := privateBlock D.A (D.block i)
  let E (i : Fin b) (ω : Coord V→Bit) := ((W i).child ω).fails
    (ChildSpec.childTape J D.A (D.block i) (D.other i) ω)
  let S (i : Fin b) := Scan.badScan J (D.other i) D.A
  let q := min p (1-p)
  let n := s+b*m
  let a := exp ((n:ℝ)^(3/4:ℝ))*((n:ℝ)^2+n)^2*(1-q)^((s:ℝ)/2)
  have each (i : Fin b) : prob J.law (S i)≤a := by
    refine scan (D.other i) D.A D.A_card D.A_subset (W i).dIn ?_
    intro x hx y hy
    apply last x _ y hy
    intro hit
    rcases mem_union.mp hx with old|other
    · exact disjoint_left.mp J.disjoint old (D.A_subset hit)
    · exact disjoint_left.mp (D.other_spec i).1 hit other
  have cost : ∑i,prob J.law (S i)≤Scalar.error q n s := calc
    _ ≤ ∑_i : Fin b,a := sum_le_sum (fun i _=>each i)
    _ = (b:ℝ)*a := by simp
    _ ≤ _ := by
      have bn : b≤n := (Nat.le_mul_of_pos_right b mp).trans (Nat.le_add_left ..)
      simpa only [a,n,q,mul_assoc] using union b s bn
  apply block_assembly J.rates J.rates_nonneg J.rates_le_one T E S J.fails
    (⟨0,bp⟩ : Fin b) (failureRate_nonneg ..) (failureRate_le_one ..)
    (fun ω h i=>Scan.parent_step (W i) ω h)
    (depends_other_block T E D.private_disjoint (fun i=>D.child_depends i (W i)))
    _ (Scan.badScan_depends (W ⟨0,bp⟩)) cost
  intro i
  simpa only [D.block_card] using (W i).child_slice_cap

/-- Lemma 2.2, both recurrences for the actual maximum failure probability
in Definition 2.1. The reserve threshold is independent of m and b. -/
theorem lemma2_2 {p : ℝ} (hp : 0<p) (hq : p<1) :
    Scalar.Recurrence (failureRate p) (min p (1-p)) := by
  apply recursion_of_instance hp hq
  obtain ⟨K,union⟩ := eventually_atTop.mp (Sizes.union_eventually (q:=min p (1-p)) ((min_le_left ..).trans hq.le))
  filter_upwards [Scan.family_scan hp hq,Sizes.child_eventually,eventually_ge_atTop K] with s scan child sK
  intro m b _ mp bp fit V fv dv J
  obtain ⟨D⟩ := blockPartition_exists J.size_B
  obtain ⟨ord,last⟩ : ∃ord : LinearOrder V,∀u∉D.A,∀v∈D.A,@LT.lt V ord.toLT u v :=
    ⟨Scan.orderLast D.A,fun _ hu _ hv=>Scan.orderLast_before D.A hu hv⟩
  obtain rfl : dv=ord.toDecidableEq := Subsingleton.elim ..
  letI : LinearOrder V := ord
  obtain ⟨ground,large⟩ := child m fit
  have nK : K≤s+b*m := sK.trans (Nat.le_add_right ..)
  exact partition_recursion bp mp J D last ground large (scan J) (union (s+b*m) nK)

end
end NearlyEven
