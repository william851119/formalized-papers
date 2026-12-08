import EvenDegeneracy.Random.Product

namespace EvenDegeneracy.Random
open Finset Real CliquePowers.Entropy
open scoped Classical
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Reveal one parity using fresh coordinates T. The event E depends only on the other coordinates. -/
theorem parity_step {p : ℝ} (hp : 0≤p) (hq : p≤1) (T A : Finset I) (sub : T⊆A) (b : Bit)
    (E : (I→Bit)→Prop) (off : ∀ u v, E (merge T u v) ↔ E (merge T (fun _=>0) v)) :
    let P := iidBits p hp hq I
    let a := exp (-2*T.card*pStar p)
    let both := prob P (fun x=>(∑i∈A,x i)=b ∧ E x)
    (1-a)/2*prob P E ≤ both ∧ both ≤ (1+a)/2*prob P E := by
  let inner := iidBits p hp hq (↥T)
  let outer := iidBits p hp hq {i : I // i∉T}
  let x0 (v : {i : I // i∉T}→Bit) := merge T (fun _=>0) v
  let a := exp (-2*T.card*pStar p)
  let wt (v : {i : I // i∉T}→Bit) := if E (x0 v) then outer.mass v else 0
  let target (v : {i : I // i∉T}→Bit) := b - ∑i∈A,x0 v i
  let mass (v : {i : I // i∉T}→Bit) := prob inner (fun u=>(∑i,u i)=target v)
  have pos (v) : 0≤wt v := by dsimp [wt]; split <;> first | exact outer.nonneg _ | exact le_rfl
  have old : prob (iidBits p hp hq I) E=∑v,wt v := by
    rw [prob_indicator,iid_split p hp hq T]
    apply sum_congr rfl
    intro v _
    by_cases h : E (x0 v)
    · have yes (u) := (off u v).mpr h
      simp only [yes,if_true,mul_one,Law.total,wt,h]
      rfl
    · have no (u) : ¬E (merge T u v) := fun he=>h ((off u v).mp he)
      simp [no,wt,h]
  have together : prob (iidBits p hp hq I) (fun x=>(∑i∈A,x i)=b ∧ E x) = ∑v,wt v*mass v := by
    rw [prob_indicator,iid_split p hp hq T]
    apply sum_congr rfl
    intro v _
    by_cases h : E (x0 v)
    · have yes (u) := (off u v).mpr h
      simp only [yes,and_true,wt,h,if_true]
      congr 1
      dsimp only [mass]
      rw [prob_indicator]
      apply sum_congr rfl
      intro u _
      rw [parity_merge T A sub u v]
      have iff : (∑i,u i) + (∑i∈A,merge T (fun _=>0) v i)=b ↔ (∑i,u i)=target v := eq_sub_iff_add_eq.symm
      simp only [iff,inner]
      congr! 6
    · have no (u) : ¬E (merge T u v) := fun he=>h ((off u v).mp he)
      simp [no,wt,h]
  have bound (v) : (1-a)/2≤mass v ∧ mass v≤(1+a)/2 := by
    simpa only [a,mass,inner,card_univ,Fintype.card_coe] using
      lemma3_7_bounds hp hq (univ : Finset (↥T)) (target v)
  dsimp only
  rw [old,together,mul_sum,mul_sum]
  constructor
  · apply sum_le_sum
    intro v _
    exact (mul_le_mul_of_nonneg_right (bound v).1 (pos v)).trans_eq (mul_comm _ _)
  · apply sum_le_sum
    intro v _
    exact (mul_comm _ _).trans_le (mul_le_mul_of_nonneg_right (bound v).2 (pos v))

end
end EvenDegeneracy.Random
