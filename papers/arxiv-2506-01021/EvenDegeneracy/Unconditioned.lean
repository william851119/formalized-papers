import EvenDegeneracy.ExponentialBound
import EvenDegeneracy.Random.Observation

namespace EvenDegeneracy
open Filter Real Finset Random CliquePowers.Entropy
open scoped Topology Classical
noncomputable section

theorem failure_unit (α p : ℝ) (hp : 0≤p) (hq : p≤1) (n : ℕ) :
    0≤failure α p hp hq n ∧ failure α p hp hq n≤1 := by
  constructor
  · exact le_max' _ _ (mem_insert_self ..)
  · apply max'_le
    intro x hx
    rcases mem_insert.mp hx with rfl | h
    · norm_num
    · obtain ⟨⟨A,G⟩,_,rfl⟩ := mem_image.mp h
      unfold failureAt
      split
      · exact prob_le_one ..
      · norm_num

/-- Conditioning on the total edge parity is part of Definition 2.1 even
when the revealed vertex set is empty. Averaging these conditional laws
bounds the original failure probability by the maximum in Definition 2.2. -/
theorem unconditioned_le_failure (α : ℝ) {p : ℝ} (hp : 0<p) (hq : p<1) (n : ℕ) :
    prob (graphLaw (Fin n) p hp.le hq.le) (fun G => ¬EvenDegenerate G) ≤
      failure α p hp.le hq.le n := by
  classical
  let P := graphLaw (Fin n) p hp.le hq.le
  let A : Finset (Fin n) := ∅
  let info := revealed A
  let F := failure α p hp.le hq.le n
  let bad := fun G : SimpleGraph (Fin n) => ¬EvenDegenerate G
  change prob P bad≤F
  rw [prob_sum_fibers P info bad]
  calc
    _ ≤ ∑ z,(push P info).mass z*F := by
      apply sum_le_sum
      intro z _
      rw [prob_push]
      by_cases feasible : ∃ G, info G=z
      · obtain ⟨G,rfl⟩ := feasible
        have live : 0<prob P (fun H => info H=info G) :=
          (graphLaw_positive hp hq G).trans_le (mass_le_prob P _ (x:=G) rfl)
        have admiss : (A.card:ℝ)≤(n:ℝ)^(1-2*α) := by
          simp only [A,card_empty,Nat.cast_zero]; positivity
        have bound := failureAt_le (α:=α) hp.le hq.le _ admiss G
        rw [failureAt_eq _ _ _ _ live] at bound
        change prob (condition P (fun H => info H=info G) live) bad≤F at bound
        rw [prob_condition,div_le_iff₀ live] at bound
        simpa [and_comm,mul_comm] using bound
      · have no (H) : info H≠z := fun eq => feasible ⟨H,eq⟩
        simp [prob,no]
    _ = _ := by rw [←sum_mul,(push P info).total,one_mul]

/-- Specialize the abstract recurrence analysis to the paper’s failure
function and use Lemma 6.1 for the base interval. -/
theorem failure_of_quarter {p α : ℝ} (hp : 0<p) (hq : p<1) (ha : 0<α) (half : α<1/2)
    (rec : Recurrence.QuarterRecurrence (failure α p hp.le hq.le) (1/2-α)) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ n : ℕ in atTop, failure α p hp.le hq.le n ≤ exp (-(C*(n:ℝ)^(1/2-α))) :=
  Recurrence.exponential_of_recurrence (by linarith) (by linarith)
    (failure_unit α p hp.le hq.le) (Completion.lemma6_1 hp hq ha half) rec

theorem unconditioned_of_quarter {p : ℝ} (hp : 0<p) (hq : p<1)
    (rec : ∀ β : ℝ, 0<β → β<1/2 →
      Recurrence.QuarterRecurrence (failure β p hp.le hq.le) (1/2-β)) (α : ℝ) (ha : 0<α) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ n : ℕ in atTop,
      prob (graphLaw (Fin n) p hp.le hq.le) (fun G => ¬EvenDegenerate G) ≤ exp (-(C*(n:ℝ)^(1/2-α))) := by
  let β := min α (1/4)
  have hβ : 0<β := lt_min ha (by norm_num)
  have half : β<1/2 := lt_of_le_of_lt (min_le_right ..) (by norm_num)
  obtain ⟨C,hC,tail⟩ := failure_of_quarter hp hq hβ half (rec β hβ half)
  refine ⟨C,hC,?_⟩
  filter_upwards [tail,eventually_ge_atTop 1] with n bound hn
  apply (unconditioned_le_failure β hp hq n).trans (bound.trans _)
  apply exp_le_exp.mpr
  apply neg_le_neg
  apply mul_le_mul_of_nonneg_left _ hC.le
  exact rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (sub_le_sub_left (min_le_left ..) _)

end
end EvenDegeneracy
