import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max

namespace BrownErdosSos.EvenUpper
open Finset
open scoped Classical
noncomputable section

/-- Half of the total number of edges on a consecutive interval, with
the right endpoint excluded. Each term is the main list length minus one. -/
def segment (m : ℕ→ℕ) (a b : ℕ) := ∑i∈Ico a b,m i

theorem segment_split (m : ℕ→ℕ) {a b c : ℕ} (ab : a≤b) (bc : b≤c) :
    segment m a b+segment m b c=segment m a c := sum_Ico_consecutive m ab bc

theorem segment_succ (m : ℕ→ℕ) {a b : ℕ} (ab : a≤b) :
    segment m a (b+1)=segment m a b+m b := sum_Ico_succ_top ab _

theorem segment_head (m : ℕ→ℕ) {a b : ℕ} (ab : a<b) :
    segment m a b=m a+segment m (a+1) b := sum_eq_sum_Ico_succ_bot ab _

@[simp] theorem segment_same (m : ℕ→ℕ) (a : ℕ) : segment m a a=0 := by simp [segment]
@[simp] theorem segment_unit (m : ℕ→ℕ) (a : ℕ) : segment m a (a+1)=m a := by simp [segment_succ]

theorem segment_mono (m : ℕ→ℕ) {a b i j : ℕ} (left : a≤i) (right : j≤b) :
    segment m i j≤segment m a b := by
  apply sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico left right) (by intros; omega)

theorem segment_lower {m : ℕ→ℕ} {a b : ℕ} (pos : ∀i,a≤i → i<b → 0<m i) :
    b-a≤segment m a b := by
  have h := sum_le_sum (s:=Ico a b) (f:=fun _=>(1:ℕ)) (g:=m)
    (fun i hi=>show 1≤m i from pos i (mem_Ico.mp hi).1 (mem_Ico.mp hi).2)
  simpa only [sum_const,Nat.card_Ico,Nat.nsmul_eq_mul,Nat.mul_one,segment] using h

theorem segment_ones {m : ℕ→ℕ} {a b : ℕ} (pos : ∀i,a≤i → i<b → 0<m i)
    (eq : segment m a b=b-a) {i : ℕ} (left : a≤i) (right : i<b) : m i=1 := by
  have one := segment_lower (m:=m) (a:=a) (b:=i) (fun x l r=>pos x l (by omega))
  have two := segment_lower (m:=m) (a:=i+1) (b:=b) (fun x l r=>pos x (by omega) r)
  have split := segment_split m left right.le
  rw [segment_head m right,eq] at split
  have lo := pos i left right; omega

structure Minimal (m : ℕ→ℕ) (h a b : ℕ) : Prop where
  nonempty : a<b
  reaches : h≤segment m a b
  remove_first : segment m (a+1) b<h
  remove_last : segment m a (b-1)<h

theorem minimal_interval {m : ℕ→ℕ} {h a b : ℕ} (hp : 0<h) (ab : a≤b) (high : h≤segment m a b) :
    ∃i j,a≤i ∧ j≤b ∧ Minimal m h i j := by
  have strict : a<b := by
    by_contra! ne
    have eq : a=b := by omega
    rw [eq,segment_same] at high; omega
  by_cases trim : h≤segment m (a+1) b
  · obtain ⟨i,j,l,r,min⟩ := minimal_interval hp (show a+1≤b by omega) trim
    exact ⟨i,j,by omega,r,min⟩
  by_cases trim' : h≤segment m a (b-1)
  · obtain ⟨i,j,l,r,min⟩ := minimal_interval hp (show a≤b-1 by omega) trim'
    exact ⟨i,j,l,by omega,min⟩
  exact ⟨a,b,le_rfl,le_rfl,strict,high,by omega,by omega⟩
termination_by b-a

/-- For a minimal interval exceeding every individual term, the sum of
the required main-list sizes is at most twice the half-target. At equality
its interior consists of ones and deleting its first term leaves h−1. -/
theorem minimal_shape {m : ℕ→ℕ} {h a b z : ℕ} (low : ∀i,i<z → 0<m i)
    (small : ∀i,i<z → m i<h) (bound : b≤z) (J : Minimal m h a b) :
    a+1<b ∧ segment m a b+(b-a)≤2*h ∧
      (2*h≤segment m a b+(b-a) →
       segment m (a+1) b=h-1 ∧ ∀i,a<i → i+1<b → m i=1) := by
  obtain ⟨ab,high,left,right⟩ := J
  have two : a+1<b := by
    by_contra! one
    have eq : b=a+1 := by omega
    rw [eq,segment_unit] at high
    have sm := small a (by omega); omega
  let v := b-1
  have av : a+1≤v := by dsimp [v]; omega
  have vb : v+1=b := by dsimp [v]; omega
  have bottom := segment_lower (m:=m) (a:=a+1) (b:=v) (fun i l r=>low i (by omega))
  have first := segment_head m ab
  have last := segment_succ m (a:=a) (b:=v) (by omega)
  have inner := segment_succ m av
  rw [vb] at last inner
  change segment m a v<h at right
  refine ⟨two,by omega,fun tight=>⟨by omega,?_⟩⟩
  intro i ai ib
  exact segment_ones (fun j (_ : a+1≤j) (r : j<v)=>low j (by omega))
    (by omega) (by omega) (by omega)

end
end BrownErdosSos.EvenUpper
