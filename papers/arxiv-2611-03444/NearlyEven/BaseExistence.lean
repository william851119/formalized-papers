import NearlyEven.BaseBound
import NearlyEven.OrderLast
import NearlyEven.FamilyScan
import NearlyEven.RecursionSizes

namespace NearlyEven
open Finset EvenDegeneracy.Random Filter
open scoped Classical
noncomputable section

private theorem scan_completion {V : Type} [Fintype V] [dec : DecidableEq V] [ord : LinearOrder V]
    (G : SimpleGraph V) (l : V→Bit) (U A : Finset V) {t : ℕ}
    (mem : Scan.remaining (U∪A) (labelAfter G l)∈Scan.family A t) :
    ∃ R⊆A,∃ final,@Run V dec G (U∪A) l R final := by
  obtain rfl : dec=ord.toDecidableEq := Subsingleton.elim ..
  exact ⟨_,(Scan.mem_family.mp mem).1,_,Scan.run G l (U∪A) (U∪A).card⟩

/-- Lemma 2.3. All sufficiently large instances have a uniform positive
probability of being completed by the matched-star construction. -/
theorem lemma2_3 {p : ℝ} (hp : 0<p) (hq : p<1) :
    ∀ᶠ n : ℕ in atTop, failureRate p n<1 := by
  have qp : 0<min p (1-p) := lt_min hp (by linarith)
  have ql : min p (1-p)<1 := (min_le_left ..).trans_lt hq
  obtain ⟨s₀,scan⟩ := eventually_atTop.mp (Scan.family_scan hp hq)
  filter_upwards [Sizes.base_eventually qp ql,eventually_ge_atTop (2*s₀+1)] with n bound large
  apply failure_lt_of_scans hp hq
  intro V inst dec J
  let s := (n-1)/2
  have size : s≤J.B.card := by rw [J.size_B]; dsimp [s]; omega
  obtain ⟨A,sub,card⟩ := exists_subset_card_eq size
  refine ⟨A,sub,?_,?_⟩
  · rw [card_sdiff_of_subset sub,J.size_B,card]; dsimp [s]; omega
  letI := Scan.orderLast A
  have before : ∀x∈J.X∪(∅:Finset V),∀y∈A,x<y := by
    intro x hx y hy
    apply Scan.orderLast_before A _ hy
    have xmem : x∈J.X := by simpa using hx
    exact fun mem=>disjoint_left.mp J.disjoint xmem (sub mem)
  have bad := (scan s (by dsimp [s]; omega) J ∅ A card sub (empty_subset _) before).trans_lt bound
  have good : ∃ω,¬Scan.badScan J ∅ A ω := by
    by_contra! no
    have all := prob_mono J.law (fun _=>True) (Scan.badScan J ∅ A) (fun ω _=>no ω)
    rw [prob_true] at all
    exact (not_lt_of_ge all) bad
  obtain ⟨ω,ok⟩ := good
  refine ⟨ω,fun U hu=>?_⟩
  let S := U∪A
  let l := J.labels ω U
  let R := Scan.remaining S (labelAfter (J.graph ω) l)
  have mem : R∈Scan.family A ⌈Real.sqrt (A.card:ℝ)⌉₊ := by
    by_contra miss
    exact ok ⟨U,hu,by simpa only [union_empty] using miss⟩
  exact @scan_completion V inst dec _ (J.graph ω) l U A _ mem

end
end NearlyEven
