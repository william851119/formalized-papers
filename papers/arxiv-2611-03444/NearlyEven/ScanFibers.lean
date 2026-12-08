import NearlyEven.FreshBit

namespace NearlyEven.Scan
open Finset EvenDegeneracy.Random CliquePowers.Entropy
open scoped Classical
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]

def AgreeOff (T : Finset I) (u v : I→Bit) := ∀i,i∉T→u i=v i

/-- A history leaves the bits in T unrevealed. If a continuation permits at
most one joint assignment on T, its probability costs a factor per bit. -/
theorem fiber_bound (θ : I→ℝ) (lo : ∀ i,0≤θ i) (hi : ∀ i,θ i≤1)
    (T : Finset I) {c : ℝ} (bound : ∀i∈T,∀b,bitMass (θ i) b≤c)
    (prior hit : (I→Bit)→Prop) (sub : ∀x,hit x→prior x)
    (fixed : ∀x y,AgreeOff T x y→prior x→prior y)
    (unique : ∀x y,AgreeOff T x y→hit x→hit y→x=y) :
    prob (bitPi θ lo hi) hit≤c^T.card*prob (bitPi θ lo hi) prior := by
  let out := bitPi (fun i : {i : I // i∉T}=>θ i) (fun i=>lo i) (fun i=>hi i)
  let ins := bitPi (fun i : ↥T=>θ i) (fun i=>lo i) (fun i=>hi i)
  have agree (u w : ↥T→Bit) (v : {i : I // i∉T}→Bit) : AgreeOff T (merge T u v) (merge T w v) := by
    intro j hj
    exact (merge_outside T u v j hj).trans (merge_outside T w v j hj).symm
  rw [prob_indicator,prob_indicator,bitPi_split θ lo hi T (fun ω=>if hit ω then 1 else 0),
    bitPi_split θ lo hi T (fun ω=>if prior ω then 1 else 0),mul_sum]
  apply sum_le_sum
  intro v _
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (out.nonneg v)
  change (∑u,ins.mass u*(if hit (merge T u v) then 1 else 0))≤c^T.card*(∑u,ins.mass u*(if prior (merge T u v) then 1 else 0))
  have cn : 0≤c^T.card := by
    rcases T.eq_empty_or_nonempty with h|⟨j,hj⟩
    · simp [h]
    · exact pow_nonneg (le_trans (by simp [bitMass];linarith [hi j] : 0≤bitMass (θ j) 0) (bound j hj 0)) _
  by_cases ex : ∃u,hit (merge T u v)
  · obtain ⟨u,hu⟩ := ex
    have pr (w : ↥T→Bit) := fixed _ _ (agree u w v) (sub _ hu)
    have iffHit (w : ↥T→Bit) : hit (merge T w v) ↔ w=u := by
      refine ⟨fun hw=>?_,fun e=>e ▸ hu⟩
      have eq := unique _ _ (agree w u v) hw hu
      funext i
      exact (merge_inside T w v i).symm.trans ((congrFun eq i).trans (merge_inside T u v i))
    simp only [iffHit,pr,if_true,mul_one,ins.total]
    simp only [mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,if_true]
    change (∏i : ↥T,bitMass (θ i) (u i))≤_
    calc
      _ ≤ ∏_i : ↥T,c := prod_le_prod (fun i _=>by
        rcases bit_cases (u i) with h|h <;> simp [h,bitMass] <;> linarith [hi i,lo i])
        (fun i _=>bound i i.property _)
      _ = _ := by simp
  · push Not at ex
    simp only [ex,if_false,mul_zero,sum_const_zero]
    exact mul_nonneg cn (sum_nonneg (fun u _=>mul_nonneg (ins.nonneg u) (by split <;> norm_num)))

end
end NearlyEven.Scan
