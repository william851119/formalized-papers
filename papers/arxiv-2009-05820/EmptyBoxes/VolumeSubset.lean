import EmptyBoxes.Basic
import Mathlib.Tactic.Linarith

namespace EmptyBoxes
open Finset
open scoped Classical
noncomputable section

/-- Keeping all lower endpoints, reduce one side until the prescribed
positive volume is attained. -/
theorem subbox_of_volume {d : ℕ} (hd : 0<d) (B : Box d) (unit : B.InUnit)
    {v : ℝ} (pos : 0<v) (le : v≤B.vol) :
    ∃ A : Box d, A.InUnit ∧ A.lo=B.lo ∧ A.vol=v ∧ ∀ x,A.Contains x → B.Contains x := by
  let i₀ : Fin d := ⟨0,hd⟩
  let t := v/B.vol
  have vp := B.volume_pos unit
  have tp : 0<t := div_pos pos vp
  have t1 : t≤1 := (div_le_one vp).mpr le
  let A : Box d := ⟨B.lo,fun i => if i=i₀ then B.lo i+t*(B.hi i-B.lo i) else B.hi i⟩
  have bound (i : Fin d) : B.lo i<A.hi i ∧ A.hi i≤B.hi i := by
    by_cases h : i=i₀
    · simp only [A,if_pos h]
      have w := sub_pos.mpr (unit i).2.1
      exact ⟨lt_add_of_pos_right _ (mul_pos tp w),by linarith [mul_le_mul_of_nonneg_right t1 w.le]⟩
    · simpa [A,h] using (unit i).2.1
  refine ⟨A,fun i => ⟨(unit i).1,(bound i).1,(bound i).2.trans (unit i).2.2⟩,rfl,?_,
    fun x hit i => ⟨(hit i).1,(hit i).2.trans_le (bound i).2⟩⟩
  have sides (i : Fin d) : A.hi i-A.lo i=(if i=i₀ then t else 1)*(B.hi i-B.lo i) := by
    by_cases h : i=i₀ <;> simp [A,h]
  simp only [Box.vol,sides,prod_mul_distrib,prod_ite_eq',mem_univ,if_true]
  change t*B.vol=v
  exact div_mul_cancel₀ _ vp.ne'

end
end EmptyBoxes
