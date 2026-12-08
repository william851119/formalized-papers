import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

namespace BrownErdosSos.Nibble
open Finset
open scoped Classical
noncomputable section
variable {X : Type*}

def weight (E : Finset X) (p : X→ℝ) (T : Finset X) :=
  (∏x∈T,p x)*(∏x∈E\T,(1-p x))
def prob (E : Finset X) (p : X→ℝ) (A : Finset X→Prop) :=
  ∑T∈E.powerset,if A T then weight E p T else 0

theorem weight_nonneg {E T : Finset X} {p : X→ℝ} (hp : ∀x∈E,0≤p x ∧ p x≤1) (sub : T⊆E) : 0≤weight E p T :=
  mul_nonneg (prod_nonneg (fun x h=>(hp x (sub h)).1))
    (prod_nonneg (fun x h=>sub_nonneg.mpr (hp x (mem_sdiff.mp h).1).2))

/-- An entire fixed set of proposals occurs with its independent product probability. -/
theorem prob_all (E : Finset X) (p : X→ℝ) (R : Finset X) (sub : R⊆E) :
    prob E p (fun T=>R⊆T) = ∏x∈R,p x := by
  let g (x : X) := if x∈R then 0 else 1-p x
  have term (T : Finset X) :
      (if R⊆T then weight E p T else 0) = (∏x∈T,p x)*∏x∈E\T,g x := by
    by_cases h : R⊆T
    · rw [if_pos h,weight]
      congr 1
      apply prod_congr rfl
      intro x hx
      have notin : x∉R := fun inR=>(mem_sdiff.mp hx).2 (h inR)
      simp [g,notin]
    · obtain ⟨x,xR,xT⟩ := Finset.not_subset.mp h
      have z := Finset.prod_eq_zero (s:=E\T) (f:=g) (mem_sdiff.mpr ⟨sub xR,xT⟩) (by simp [g,xR])
      simp only [if_neg h,z,mul_zero]
  have xy (x : X) : p x+g x=if x∈R then p x else 1 := by
    by_cases m : x∈R <;> simp [g,m]
  have total : prob E p (fun T=>R⊆T)=∑T∈E.powerset,((∏x∈T,p x)*∏x∈E\T,g x) := by
    apply sum_congr rfl
    intro T _
    by_cases h : R⊆T <;> simpa only [h,if_true,if_false] using term T
  rw [total,←prod_add]
  simp only [xy]
  rw [prod_ite]
  have eq : E.filter (·∈R)=R := by ext x; simp; exact fun h=>sub h
  simp [eq]

theorem prob_total (E : Finset X) (p : X→ℝ) : ∑T∈E.powerset,weight E p T=1 := by
  simpa [prob] using prob_all E p ∅ (empty_subset _)

theorem prob_nonneg {E : Finset X} {p : X→ℝ} (hp : ∀x∈E,0≤p x ∧ p x≤1) (A : Finset X→Prop) :
    0≤prob E p A := by
  apply sum_nonneg
  intro T h
  split <;> first | exact weight_nonneg hp (mem_powerset.mp h) | exact le_rfl

theorem prob_union_le {E : Finset X} {p : X→ℝ} (hp : ∀x∈E,0≤p x ∧ p x≤1)
    {L : Type*} (I : Finset L) (F : L→Finset X→Prop) (A : Finset X→Prop)
    (cover : ∀T⊆E,A T → ∃i∈I,F i T) : prob E p A ≤∑i∈I,prob E p (F i) := by
  unfold prob
  rw [sum_comm]
  apply sum_le_sum
  intro T hT
  have hn (i : L) : 0≤(if F i T then weight E p T else 0) := by
    split <;> first | exact weight_nonneg hp (mem_powerset.mp hT) | exact le_rfl
  split
  · rename_i hit
    obtain ⟨i,hi,mem⟩ := cover T (mem_powerset.mp hT) hit
    simpa only [if_pos mem] using single_le_sum (fun j _=>hn j) hi
  · exact sum_nonneg (fun j _=>hn j)

end
end BrownErdosSos.Nibble
