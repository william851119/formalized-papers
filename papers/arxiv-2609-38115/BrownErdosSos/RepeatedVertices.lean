import BrownErdosSos.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace BrownErdosSos
open Finset
open scoped Classical
noncomputable section
variable {I V : Type*} [Fintype I] [Fintype V] [DecidableEq V]

def multiplicity (B : I→Finset V) (v : V) := (univ.filter fun i=>v∈B i).card

theorem sum_multiplicity (B : I→Finset V) (keep : V→Prop) :
    (∑v,if keep v then multiplicity B v else 0)=∑i,((B i).filter keep).card := by
  classical
  calc _ = ∑v,∑i : I,if v∈B i ∧ keep v then 1 else 0 := by
         refine sum_congr rfl fun v _=>?_
         by_cases yes : keep v <;> simp [yes,multiplicity]
       _ = _ := by
         rw [sum_comm]
         refine sum_congr rfl fun i _=>?_
         simp only [sum_boole,Nat.cast_id]
         apply congrArg card
         ext v
         simp

/-- If every one of 2h sets shares a vertex with another, their union
uses at least h fewer vertices than the sum of their sizes. -/
theorem union_deficit (B : I→Finset V) {s h : ℕ} (sizes : ∀i,(B i).card=s)
    (many : 2*h≤Fintype.card I) (sharedVertex : ∀i,∃v∈B i,2≤multiplicity B v) :
    (univ.biUnion B).card+h≤Fintype.card I*s := by
  classical
  let m := multiplicity B
  let U := univ.biUnion B
  have live (v : V) : v∈U ↔ 0<m v := by simp [U,m,multiplicity,card_pos,Finset.Nonempty]
  have total : ∑v,m v=Fintype.card I*s := by
    simpa [m,sizes] using sum_multiplicity B (fun _=>True)
  have shared : Fintype.card I≤∑v,if 2≤m v then m v else 0 := by
    calc Fintype.card I = ∑_i : I,1 := by simp
         _ ≤ ∑i,((B i).filter fun v=>2≤m v).card := sum_le_sum (fun i _=>by
           obtain ⟨v,inside,twice⟩ := sharedVertex i
           exact card_pos.mpr ⟨v,mem_filter.mpr ⟨inside,twice⟩⟩)
         _ = (∑v,if 2≤m v then m v else 0) := by
           convert (sum_multiplicity B (fun v=>2≤m v)).symm using 1 <;> congr!
  have point (v : V) : 2*(if v∈U then 1 else 0)+(if 2≤m v then m v else 0)≤2*m v := by
    simp only [live]
    split_ifs <;> omega
  have bound := sum_le_sum (s:=univ) fun v _=>point v
  simp only [sum_add_distrib,←mul_sum,sum_boole,Nat.cast_id,filter_mem_eq_inter,univ_inter,total] at bound
  change U.card+h≤_
  omega

end
end BrownErdosSos
