import NearlyEven.ScanRows
import EvenDegeneracy.Random.Events

namespace NearlyEven.Scan
open Finset EvenDegeneracy.Random CliquePowers.Entropy
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [LinearOrder V]

def queryRow (T : Finset V) (x : V) : Finset (Coord V) :=
  insert (.inr x) ((star x T).image Sum.inl)

omit [Fintype V] in
theorem query_sum (T : Finset V) (x : V) (u : Tape V) :
    (∑i∈queryRow T x,u i)=tapeLabels u T x := by
  rw [queryRow,sum_insert (by simp),sum_image (fun _ _ _ _ eq=>Sum.inl.inj eq),tapeLabels_eq]
  unfold labelAfter
  congr 1
  rw [sum_edges,←edgeParity_star]
  have inv : encode (decode (fun e=>u (.inl e)))=(fun e=>u (.inl e)) := (edgeCoordinates V).left_inv _
  simp [edgeParity,inv]

/-- At a query, a fresh initial label or a fresh incident edge bounds both
conditional outcomes, even after fixing the earlier observations. -/
theorem query_probability (θ : Coord V→ℝ) (lo : ∀i,0≤θ i) (hi : ∀i,θ i≤1) (T : Finset V) (x : V)
    (i : Coord V) (member : i∈queryRow T x) {q : ℝ} (bounds : q≤θ i ∧ θ i≤1-q)
    (prior : Tape V→Prop) (fresh : ∀v,prior (fill i 0 v) ↔ prior (fill i 1 v)) :
    q*prob (bitPi θ lo hi) prior≤prob (bitPi θ lo hi) (fun u=>prior u ∧ tapeLabels u T x=0) ∧
    prob (bitPi θ lo hi) (fun u=>prior u ∧ tapeLabels u T x=0)≤(1-q)*prob (bitPi θ lo hi) prior := by
  let D := bitPi θ lo hi
  have cap (b : Bit) : prob D (fun u=>prior u ∧ tapeLabels u T x=b)≤(1-q)*prob D prior := by
    apply restricted_bit_event θ lo hi i bounds.1 bounds.2 _ _ fresh
    intro v ⟨a,c⟩
    have sumEq : (∑j∈(queryRow T x).erase i,fill i 0 v j)=∑j∈(queryRow T x).erase i,fill i 1 v j := by
      apply sum_congr rfl
      intro j m
      rw [fill_there _ _ _ (mem_erase.mp m).1,fill_there _ _ _ (mem_erase.mp m).1]
    rw [←query_sum,←add_sum_erase _ _ member,fill_here,zero_add] at a
    rw [←query_sum,←add_sum_erase _ _ member,fill_here,←sumEq,a] at c
    have contra := add_right_cancel (show (1:Bit)+b=0+b by rw [zero_add];exact c)
    exact one_ne_zero contra
  refine ⟨?_,cap 0⟩
  have split := prob_add_compl D (fun u=>tapeLabels u T x=0) prior
  have eq : (fun u=>prior u ∧ ¬tapeLabels u T x=0)=(fun u=>prior u ∧ tapeLabels u T x=1) := by
    funext u; rcases bit_cases (tapeLabels u T x) with z|z <;> simp [z]
  rw [eq] at split
  linarith [cap 1]

end
end NearlyEven.Scan
