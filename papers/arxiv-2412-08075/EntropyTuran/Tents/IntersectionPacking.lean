import EntropyTuran.Tents.IntersectionBall
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Finset.Max
import Mathlib.Analysis.SpecificLimits.Normed

namespace EntropyTuran.Tents
open Finset Real Filter
open scoped BigOperators Topology
noncomputable section

/-- A maximal independent set in the auxiliary graph covers all k-sets
by its closed neighborhoods. This proves the independent-set lower bound
used in Theorem 1.8 for this regular auxiliary graph. -/
theorem intersection_packing (k : ℕ) {α : ℝ} (half : 1/2<α) (lt : α<1) :
    ∃ A : Finset (Finset (Fin (2*k))),
      (∀ e ∈ A, e.card = k) ∧
      (A : Set (Finset (Fin (2*k)))).Pairwise (fun e f => ((e∩f).card:ℝ) < α*k) ∧
      ((2*k).choose k:ℝ) ≤ A.card * exp (2*binEntropy α)^k := by
  classical
  let ground := (univ : Finset (Fin (2*k))).powersetCard k
  let sep (e f : Finset (Fin (2*k))) := ((e∩f).card:ℝ) < α*k
  let families := ground.powerset.filter (fun (A : Finset (Finset (Fin (2*k)))) =>
    (A : Set (Finset (Fin (2*k)))).Pairwise sep)
  have empty : ∅ ∈ families := by simp [families]
  obtain ⟨A,mem,maximal⟩ := exists_max_image families Finset.card ⟨_,empty⟩
  have sub := mem_powerset.mp (mem_filter.mp mem).1
  have independent := (mem_filter.mp mem).2
  have uniform (e) (he : e ∈ ground) : e.card=k := (mem_powersetCard.mp he).2
  have cover : ground ⊆ A.biUnion (intersectionBall k α) := by
    intro e he
    by_contra off
    have far (f) (hf : f∈A) : sep f e := by
      by_contra near
      apply off
      exact mem_biUnion.mpr ⟨f,hf,mem_intersectionBall.mpr ⟨uniform e he,le_of_not_gt near⟩⟩
    have absent : e∉A := by
      intro inside
      have impossible := far e inside
      have kth : ((e∩e).card:ℝ)=k := by simp [uniform e he]
      exact (not_lt_of_ge (show α*k ≤ ((e∩e).card:ℝ) by
        rw [kth]; exact mul_le_of_le_one_left (Nat.cast_nonneg _) lt.le)) impossible
    have good : insert e A ∈ families := by
      apply mem_filter.mpr
      refine ⟨mem_powerset.mpr (insert_subset he sub),?_⟩
      rw [coe_insert]
      apply independent.insert
      intro f hf _
      exact ⟨by simpa [sep,inter_comm] using far f hf,far f hf⟩
    have h := maximal (insert e A) good
    rw [card_insert_of_notMem absent] at h
    omega
  refine ⟨A,fun e he => uniform e (sub he),independent,?_⟩
  have countNat := (card_le_card cover).trans card_biUnion_le
  have count : (ground.card:ℝ) ≤ ∑ e ∈ A, ((intersectionBall k α e).card:ℝ) := by exact_mod_cast countNat
  have volumes := sum_le_sum (fun e he => intersectionBall_card_le half lt e (uniform e (sub he)))
  simpa [ground] using count.trans volumes

/-- If the binary entropy in bits is below 1/2, the family contains more
than 2^k edges for every sufficiently large k. -/
theorem many_separated_edges {α : ℝ} (half : 1/2<α) (lt : α<1)
    (entropy : 2*binEntropy α < log 2) :
    ∀ᶠ k : ℕ in atTop, ∃ A : Finset (Finset (Fin (2*k))),
      (∀ e ∈ A, e.card=k) ∧ (A : Set (Finset (Fin (2*k)))).Pairwise (fun e f => ((e∩f).card:ℝ) < α*k) ∧
      2^k < A.card := by
  let b := exp (2*binEntropy α)
  have bp : 0<b := exp_pos _
  have b2 : b<2 := (exp_lt_exp.mpr entropy).trans_eq (exp_log (by norm_num : (0:ℝ)<2))
  have lim := tendsto_pow_const_mul_const_pow_of_lt_one 1 (show 0 ≤ b/2 by positivity) (show b/2<1 by linarith)
  filter_upwards [eventually_ge_atTop (4:ℕ), lim.eventually_lt_const (by norm_num : (0:ℝ)<1)] with k hk small
  obtain ⟨A,uniform,sep,count⟩ := intersection_packing k half lt
  refine ⟨A,uniform,sep,?_⟩
  by_contra! few
  have central : (4:ℝ)^k < (k:ℝ)*((2*k).choose k:ℝ) := by
    exact_mod_cast Nat.four_pow_lt_mul_centralBinom k hk
  have few' : (A.card:ℝ) ≤ (2:ℝ)^k := by exact_mod_cast few
  have tooSmall := count.trans (mul_le_mul_of_nonneg_right few' (pow_nonneg bp.le _))
  have contradiction := central.trans_le (mul_le_mul_of_nonneg_left tooSmall (Nat.cast_nonneg _))
  change (4:ℝ)^k < k*((2:ℝ)^k*b^k) at contradiction
  simp only [pow_one,div_pow] at small
  rw [← mul_div_assoc,div_lt_one (by positivity)] at small
  have pos : 0 < (2:ℝ)^k := by positivity
  have scale := mul_lt_mul_of_pos_left small pos
  rw [show (4:ℝ)=2*2 by norm_num, mul_pow] at contradiction
  linarith

theorem exists_intersection_threshold :
    ∃ α : ℝ, 1/2<α ∧ α<1 ∧ 2*binEntropy α < log 2 := by
  let a (n : ℕ) : ℝ := 1-1/((n:ℝ)+1)
  have al : Tendsto a atTop (𝓝 1) := by
    simpa [a] using (tendsto_const_nhds (x:=(1:ℝ))).sub tendsto_one_div_add_atTop_nhds_zero_nat
  have bl : Tendsto (fun n => 2*binEntropy (a n)) atTop (𝓝 0) := by
    simpa using (binEntropy_continuous.continuousAt.tendsto.comp al).const_mul 2
  obtain ⟨n,h1,h2⟩ := (al.eventually_const_lt (by norm_num : (1:ℝ)/2<1)).and
    (bl.eventually_lt_const (log_pos (by norm_num : (1:ℝ)<2))) |>.exists
  exact ⟨a n,h1,sub_lt_self _ (by positivity),h2⟩

end
end EntropyTuran.Tents
