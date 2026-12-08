import EdgeInducibility.LocalMatching
import EdgeInducibility.LocalOrder
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Data.Fintype.BigOperators

namespace EdgeInducibility.LocalGraph
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} {G : LocalGraph V}

private def hit {X : Type*} (x y : X) : ℝ := if x=y then 1 else 0

private theorem hit_nonneg {X : Type*} (x y : X) : 0≤hit x y := by
  unfold hit
  split <;> simp

private theorem hit_mate (x y : V×Bool) : hit x (mate y)=hit (mate x) y := by
  have iff : x=mate y ↔ mate x=y := by constructor <;> rintro rfl <;> simp
  by_cases h : x=mate y <;> simp [hit,h,mt iff.mpr] at *

private def traversals {k : ℕ} (v : Fin (k+1)→V×Bool) (x y : V×Bool) : ℝ :=
  ∑i, (hit x (v i)*hit y (mate (v (i+1))) + hit y (v i)*hit x (mate (v (i+1))))

private theorem traversal_nonneg {k : ℕ} (v : Fin (k+1)→V×Bool) (x y : V×Bool) :
    0≤traversals v x y :=
  sum_nonneg fun _ _=>add_nonneg (mul_nonneg (hit_nonneg _ _) (hit_nonneg _ _))
    (mul_nonneg (hit_nonneg _ _) (hit_nonneg _ _))

private theorem traversal_symm {k : ℕ} (v : Fin (k+1)→V×Bool) (x y : V×Bool) :
    traversals v x y=traversals v y x := by simp only [traversals,add_comm]

private theorem row_traversals [Fintype V] {k : ℕ} (v : Fin (k+1)→V×Bool) (x : V×Bool) :
    ∑y,traversals v x y = ∑i,hit x (v i) + ∑i,hit (mate x) (v i) := by
  unfold traversals
  rw [sum_comm]
  have total (z : V×Bool) : ∑y,hit y z=1 := by
    convert Fintype.sum_ite_eq' z (fun _=>(1:ℝ)) using 1
    apply sum_congr rfl
    intro y _
    by_cases h : y=z <;> simp [hit,h]
  simp only [sum_add_distrib,←mul_sum,←sum_mul,total,mul_one,one_mul]
  congr 1
  change (∑i,hit x (mate (v (i+1))))=_
  simp_rw [hit_mate]
  exact Equiv.sum_comp (Equiv.addRight (1 : Fin (k+1))) (fun i=>hit (mate x) (v i))

private theorem edge_support {k : ℕ} (v : Fin (k+1)→V×Bool) (walk : ∀i,G.Arc (v i) (v (i+1)))
    {x y : V×Bool} (absent : ¬G.matched.Adj x y) : traversals v x y=0 := by
  apply sum_eq_zero
  intro i _
  have e : G.matched.Adj (v i) (mate (v (i+1))) := Or.inr (walk i)
  have no : ¬(x=v i ∧ y=mate (v (i+1))) := by rintro ⟨rfl,rfl⟩; exact absent e
  have rev : ¬(y=v i ∧ x=mate (v (i+1))) := by rintro ⟨rfl,rfl⟩; exact absent e.symm
  by_cases h : x=v i <;> by_cases j : y=v i <;> simp_all [hit]

private theorem traversal_pos {k : ℕ} (v : Fin (k+1)→V×Bool) (i : Fin (k+1)) :
    0<traversals v (v i) (mate (v (i+1))) := by
  unfold traversals
  apply sum_pos'
  · intro _ _
    exact add_nonneg (mul_nonneg (hit_nonneg _ _) (hit_nonneg _ _))
      (mul_nonneg (hit_nonneg _ _) (hit_nonneg _ _))
  · refine ⟨i,mem_univ _,?_⟩
    have a := mul_nonneg (hit_nonneg (mate (v (i+1))) (v i)) (hit_nonneg (v i) (mate (v (i+1))))
    have self (z : V×Bool) : hit z z=1 := by simp [hit]
    rw [self,self,one_mul]
    linarith

/-- Traverse a closed walk in the double cover, symmetrize the edge counts
and subtract their local total from the matching edges. -/
theorem not_unique_of_closed [Fintype V] (closed : G.AlternatingClosed) : ¬G.VerticalUnique := by
  obtain ⟨k,v,walk⟩ := G.alternating_iff_double.mp closed
  let a := traversals v
  let row (x : V×Bool) := ∑y,a x y
  let cap : ℝ := 1+∑x,row x
  have positive (x y) : 0≤a x y := traversal_nonneg v x y
  have row_pos (x) : 0≤row x := sum_nonneg fun _ _=>positive _ _
  have cap_pos : 0<cap := by
    have := sum_nonneg (s:=univ) (fun x _=>row_pos x)
    dsimp [cap]
    linarith
  have room (x) : row x≤cap := by
    have := single_le_sum (f:=row) (fun i _=>row_pos i) (mem_univ x)
    dsimp [cap]
    linarith
  have same (x) : row (mate x)=row x := by
    simp only [row,a,row_traversals,mate_mate,add_comm]
  let w (x y) := (a x y + (if y=mate x then cap-row x else 0))/cap
  have total (x) : ∑ y,w x y=1 := by
    simp only [w,←sum_div,sum_add_distrib,sum_ite_eq',mem_univ,if_true]
    change (row x+(cap-row x))/cap=1
    rw [add_sub_cancel _ _,div_self cap_pos.ne']
  have perfect : FractionalPerfect G.matched w := by
    refine ⟨⟨?_,?_,?_,fun x=>(total x).le⟩,total⟩
    · intro x y
      have iff : y=mate x ↔ x=mate y := by constructor <;> rintro rfl <;> simp
      by_cases h : y=mate x
      · subst y
        simp only [w,mate_mate,same,traversal_symm v x (mate x),a]
      · simp only [w,if_neg h,if_neg (mt iff.mpr h),a,traversal_symm v x y]
    · intro x y
      apply div_nonneg _ cap_pos.le
      apply add_nonneg (positive _ _)
      split <;> first | exact sub_nonneg.mpr (room x) | exact le_rfl
    · intro x y absent
      have ne : y≠mate x := fun eq=>absent (Or.inl ((mate_eq_iff _ _).mp eq))
      simp [w,a,ne,edge_support v walk absent]
  intro only
  have eq := congrFun (congrFun (only w perfect) (v 0)) (mate (v (0+1)))
  have sep : (v 0).1≠(v (0+1)).1 := by
    have e := walk 0
    change 0<G.mult ((v 0).1,(v 0).2) ((v (0+1)).1,!((v (0+1)).2)) at e
    intro h
    rw [h,G.loopless] at e
    omega
  have ne : mate (v (0+1))≠mate (v 0) := fun h=>sep (congrArg Prod.fst h).symm
  have pos := div_pos (traversal_pos v 0) cap_pos
  simp only [w,verticalWeight,if_neg ne,add_zero,a] at eq
  exact pos.ne' eq

end
end EdgeInducibility.LocalGraph
