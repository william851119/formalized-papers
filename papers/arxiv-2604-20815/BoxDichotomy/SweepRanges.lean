import BoxDichotomy.SweepCover
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Find

namespace BoxDichotomy.Sweep
open Finset
open scoped Classical
noncomputable section

/-- Consecutive integer labels with an exclusive right endpoint. -/
def interval (n lo hi : ℕ) : Finset (Fin n) := univ.filter (fun v=>lo≤v.val ∧ v.val<hi)

@[simp] theorem in_interval {n lo hi : ℕ} (v : Fin n) :
    v∈interval n lo hi ↔ lo≤v.val ∧ v.val<hi := by simp [interval]

def load {n} (A : Finset (Fin n)) (lo hi : ℕ) := ((interval n lo hi)∩A).card

theorem load_join {n lo mid hi : ℕ} (A : Finset (Fin n)) (lm : lo≤mid) (mh : mid≤hi) :
    load A lo hi = load A lo mid + load A mid hi := by
  let X := interval n lo mid∩A
  let Y := interval n mid hi∩A
  have disj : Disjoint X Y := disjoint_left.mpr (by
    intro v x y
    have a := (in_interval _).mp (mem_inter.mp x).1
    have b := (in_interval _).mp (mem_inter.mp y).1
    omega)
  have eq : interval n lo hi∩A=X∪Y := by
    ext v
    simp only [X,Y,mem_inter,mem_union,in_interval]
    constructor
    · rintro ⟨⟨low,high⟩,hv⟩
      by_cases middle : v.val<mid <;> simp_all
    · rintro (h|h) <;> exact ⟨⟨by omega,by omega⟩,h.2⟩
  exact (congrArg card eq).trans (card_union_of_disjoint disj)

theorem load_zero {n lo : ℕ} (A : Finset (Fin n)) : load A lo lo=0 := by
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro v hv
  have bad := (in_interval _).mp (mem_inter.mp hv).1
  omega

theorem load_single {n i : ℕ} (A : Finset (Fin n)) : load A i (i+1)≤1 := by
  apply Finset.card_le_one.mpr
  intro u hu v hv
  have a := (in_interval _).mp (mem_inter.mp hu).1
  have b := (in_interval _).mp (mem_inter.mp hv).1
  exact Fin.ext (by omega)

theorem split_at_load {n lo hi target : ℕ} (A : Finset (Fin n)) (proper : lo≤hi)
    (size : target≤load A lo hi) :
    ∃ cut,lo≤cut ∧ cut≤hi ∧ load A lo cut=target := by
  let ok (m:ℕ) := lo≤m ∧ target≤load A lo m
  have good : ∃m,ok m := ⟨hi,proper,size⟩
  let i := Nat.find good
  obtain ⟨lower,high⟩ := Nat.find_spec good
  have upper : i≤hi := Nat.find_min' good ⟨proper,size⟩
  refine ⟨i,lower,upper,le_antisymm ?_ high⟩
  by_cases zero : i=lo
  · simp [zero,load_zero]
  obtain ⟨j,eq⟩ := Nat.exists_eq_succ_of_ne_zero (show i≠0 by omega)
  have small := Nat.find_min good (m:=j) (show j<i by omega)
  have lj : lo≤j := by omega
  have below : load A lo j<target := by
    exact lt_of_not_ge (fun h=>small ⟨lj,h⟩)
  have step := load_join A lj (show j≤j+1 by omega)
  have inc := load_single (i:=j) A
  rw [eq]
  change load A lo (j+1) ≤ target
  omega

/-- A box of load at most 8t is either retained or split into two newborn
boxes whose loads both lie between 2t and 4t. -/
theorem newborn_split {n lo hi t : ℕ} (A : Finset (Fin n)) (proper : lo≤hi)
    (large : 4*t<load A lo hi) (small : load A lo hi≤8*t) :
    ∃ cut,lo≤cut ∧ cut≤hi ∧ 2*t≤load A lo cut ∧ load A lo cut≤4*t ∧
      2*t≤load A cut hi ∧ load A cut hi≤4*t := by
  let z := load A lo hi/2
  obtain ⟨cut,lc,ch,left⟩ := split_at_load (target:=z) A proper (Nat.div_le_self ..)
  have whole := load_join A lc ch
  exact ⟨cut,lc,ch,by dsimp [z] at left; omega,by dsimp [z] at left; omega,
    by dsimp [z] at left; omega,by dsimp [z] at left; omega⟩

end
end BoxDichotomy.Sweep
