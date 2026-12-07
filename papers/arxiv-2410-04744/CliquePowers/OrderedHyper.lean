import CliquePowers.OrderedProfile

namespace CliquePowers.Ordered
open Finset Real Entropy
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {t : ℕ}

private theorem sum_completions (H : Finset (Finset V)) (j m : ℕ) (p : ℝ) (hp : 0<p) :
    (∑ v : all V j, ((completions (m:=m) H v).card:ℝ)^p) ≤
      (j.factorial:ℝ)*(m.factorial:ℝ)^p*hyperPower H j p := by
  classical
  have hu : Uniform ((univ : Finset V).powersetCard j) j :=
    fun _ h => (mem_powersetCard.mp h).2
  have eq := sum_over_members hu (fun S => (codegree H S:ℝ)^p)
  change (∑ v : all V j, (codegree H v.1.val:ℝ)^p) = j.factorial • hyperPower H j p at eq
  calc
    _ ≤ ∑ v : all V j, (m.factorial:ℝ)^p * (codegree H v.1.val:ℝ)^p := by
      apply sum_le_sum
      intro v _
      have cap : ((completions (m:=m) H v).card:ℝ) ≤ (m.factorial:ℝ)*codegree H v.1.val := by
        exact_mod_cast completions_card (m:=m) H v
      rw [←mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
      exact rpow_le_rpow (Nat.cast_nonneg _) cap hp.le
    _ = _ := by rw [←mul_sum,eq,nsmul_eq_mul]; ring

private theorem sum_completions_pos (H : Finset (Finset V)) {j r : ℕ} (hj : j≤r) (hr : r≤t)
    (w : Ordered (hyperCliques H r t) t) (p : ℝ) :
    0 < ∑ v : all V j, ((completions (m:=r-j) H v).card:ℝ)^p := by
  let S := segment w 0 j (by omega)
  have positive : 0<((completions (m:=r-j) H S).card:ℝ) :=
    Nat.cast_pos.mpr (card_pos.mpr ⟨_,segments_possible hj hr w⟩)
  apply (rpow_pos_of_pos positive p).trans_le
  apply single_le_sum (s:=univ) (f:=fun v : all V j => ((completions (m:=r-j) H v).card:ℝ)^p)
    (fun v _ => rpow_nonneg (Nat.cast_nonneg _) p) (mem_univ S)

/-- Appendix (7). The j-prefix contributes j! distinct orderings. Given that
prefix, each possible r-edge contributes at most (r−j)! ordered completions. -/
theorem equation7 (H : Finset (Finset V)) {j r : ℕ} (hj : j≤r) (hr : r≤t)
    (ne : Nonempty (Ordered (hyperCliques H r t) t)) (p : ℝ) (hp : 0<p) :
    prefixH (law ne) tuple j+p*(prefixH (law ne) tuple r-prefixH (law ne) tuple j) ≤
      log ((j.factorial:ℝ)*((r-j).factorial:ℝ)^p*hyperPower H j p) := by
  classical
  let T (w : Ordered (hyperCliques H r t) t) : all V j := segment w 0 j (by omega)
  let X (w : Ordered (hyperCliques H r t) t) : all V (r-j) := segment w j (r-j) (by omega)
  let allow (v : all V j) := completions (m:=r-j) H v
  have possible (a) (_ : 0<(law ne).mass a) : X a∈allow (T a) := segments_possible hj hr a
  have bound := power_fiber (law ne) T X allow possible p hp
  have eqj : prefixH (law ne) tuple j=nats (push (law ne) T) := prefix_segment ne j (hj.trans hr)
  have eqr : prefixH (law ne) tuple r=nats (push (law ne) (fun a => (T a,X a))) :=
    joint_segments ne hj hr
  rw [eqj,eqr]
  exact bound.trans (Real.log_le_log (sum_completions_pos H hj hr (Classical.choice ne) p)
    (sum_completions H j (r-j) p hp))

/-- Exponentiated estimate (7), in the two products used in Appendix A. -/
theorem hyper_entropy_power (H : Finset (Finset V)) {j r : ℕ} (hj : j≤r) (hr : r≤t)
    (ne : Nonempty (Ordered (hyperCliques H r t) t)) (p : ℝ) (hp : 0<p) :
    profileBlock (profile ne) 0 j * (profileBlock (profile ne) j (r-j))^p ≤
      (j.factorial:ℝ)*((r-j).factorial:ℝ)^p*hyperPower H j p := by
  have pos := (sum_completions_pos H hj hr (Classical.choice ne) p).trans_le (sum_completions H j (r-j) p hp)
  have h := exp_le_exp.mpr (equation7 H hj hr ne p hp)
  rw [exp_log pos,exp_add,mul_comm p,exp_mul] at h
  rw [prefix_block ne j (by omega),segment_block ne j (r-j) (by omega),show j+(r-j)=r by omega]
  exact h

end
end CliquePowers.Ordered
