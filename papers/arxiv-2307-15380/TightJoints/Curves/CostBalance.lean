import TightJoints.Curves.Configuration
import TightJoints.CappedCosts

namespace TightJoints.Curves.Configuration
open Finset
open scoped Classical
noncomputable section
variable {K P L : Type*} [Field K] [Fintype P] [Fintype L] {d : ℕ} (C : Configuration K P L d)

def totalCost (T : Finset P) : ℝ := Capped.cost C.curvePoints (fun l => (C.curve l).degree) T

private theorem picked (p : P) : univ.filter (fun l => p∈C.curvePoints l)=univ.image (C.pick p) := by
  ext l
  simp

theorem incidences (T : Finset P) : (∑ l,((C.curvePoints l)∩T).card)=d*T.card := by
  classical
  have count (l : L) : ((C.curvePoints l)∩T).card = ∑ p∈T,if p∈C.curvePoints l then 1 else 0 := by
    simp [-mem_curvePoints,inter_comm]
  simp_rw [count]
  rw [sum_comm]
  simp [card_image_of_injective _ (C.pick_injective _),mul_comm]

omit [Fintype L] in
private theorem weight_eq (l : L) :
    Capped.weight C.curvePoints (fun l => (C.curve l).degree) l =
      (((C.curvePoints l).card-C.cost l : ℕ):ℝ) := by
  have le : C.cost l≤(C.curvePoints l).card := min_le_right ..
  rw [Nat.cast_sub le]
  simp [Capped.weight,Capped.fee,cost]

theorem totalCost_univ : C.totalCost univ = ∑ l,(C.cost l:ℝ) := by
  simp [totalCost,Capped.cost,Capped.fee,cost]

/-- Lemma 5.7 in its capped-degree form. A curve with fewer marked points
than its degree imposes no jet constraint and contributes zero excess. -/
theorem lemma5_7 [Nonempty P]
    (critical : ∀ T : Finset P, T.Nonempty → T≠univ →
      C.totalCost univ/(Fintype.card P:ℝ)<C.totalCost T/T.card) :
    ∃ z : P→ℝ, (∀ p,0<z p) ∧ ∀ p,
      (∑ i,C.beta z p i) = C.totalCost univ/(Fintype.card P:ℝ) := by
  classical
  let δ (l : L) := (C.curve l).degree
  let w := Capped.weight C.curvePoints δ
  let μ := (d:ℝ)-C.totalCost univ/(Fintype.card P:ℝ)
  have empty (l : L) (h : ¬(C.curvePoints l).Nonempty) : w l=0 := by
    have e := not_nonempty_iff_eq_empty.mp h
    simp [w,Capped.weight,Capped.fee,e]
  obtain ⟨z,pos,bal⟩ := Mass.balance_allow_empty C.curvePoints w μ empty
    (fun l => Capped.weight_nonneg _ δ l) (Capped.total _ δ C.incidences) (Capped.cuts _ δ C.incidences critical)
  refine ⟨z,pos,fun p => ?_⟩
  have eq : Mass.score C.curvePoints w z p =
      ∑ i, w (C.pick p i)*z p/(∑ q∈C.curvePoints (C.pick p i),z q) := by
    simp only [Mass.score,Mass.share,mul_ite,mul_zero,←sum_filter,C.picked,
      sum_image (fun i _ j _ h => C.pick_injective p h),mul_div_assoc]
  have bp := (eq.symm.trans (bal p))
  simp only [beta,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
  have hw (l : L) : (((C.curvePoints l).card-C.cost l : ℕ):ℝ)=w l := (C.weight_eq l).symm
  simp_rw [hw]
  rw [bp]
  dsimp [μ]
  ring

end
end TightJoints.Curves.Configuration
