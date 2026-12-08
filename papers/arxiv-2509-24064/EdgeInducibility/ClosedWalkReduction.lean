import EdgeInducibility.LocalGraph
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Card

namespace EdgeInducibility.LocalGraph
open Finset
open scoped Classical

theorem shorter_arc {X : Type*} {R : X→X→Prop} {k : ℕ} (v : Fin (k+1)→X)
    (edges : ∀i,R (v i) (v (i+1))) {i j : Fin (k+1)} (lt : i<j) (same : v i=v j) :
    ∃ l<k, ∃ w : Fin (l+1)→X,∀s,R (w s) (w (s+1)) := by
  let l := j.val-i.val-1
  have diff : i.val+l+1=j.val := by dsimp [l]; change i.val<j.val at lt; omega
  have lk : l<k := by have := j.isLt; omega
  let index (s : Fin (l+1)) : Fin (k+1) := ⟨i.val+s.val,by have := s.isLt; have := j.isLt; omega⟩
  refine ⟨l,lk,v∘index,?_⟩
  intro s
  have not_last : index s≠Fin.last k := by
    intro eq
    have num := congrArg Fin.val eq
    change i.val+s.val=k at num
    have := s.isLt
    have := j.isLt
    omega
  have cut := edges (index s)
  change R (v (index s)) (v (index (s+1)))
  by_cases last : s=Fin.last l
  · have next : index s+1=j := by
      apply Fin.ext
      rw [Fin.val_add_one,if_neg not_last]
      simpa only [last,index,Fin.val_last] using diff
    have start : index (s+1)=i := by rw [last,Fin.last_add_one]; apply Fin.ext; simp [index]
    simpa only [next,start,same] using cut
  · have next : index (s+1)=index s+1 := by
      apply Fin.ext
      change i.val+(s+1).val=(index s+1).val
      rw [Fin.val_add_one,if_neg last,Fin.val_add_one,if_neg not_last]
      change i.val+(s.val+1)=i.val+s.val+1
      omega
    simpa only [next] using cut

theorem simple_cycle_of_closed {X : Type*} {R : X→X→Prop} (h : DirectedClosed R) :
    ∃ k,∃ v : Fin (k+1)→X, Function.Injective v ∧ ∀i,R (v i) (v (i+1)) := by
  let k := Nat.find h
  obtain ⟨v,arcs⟩ := Nat.find_spec h
  refine ⟨k,v,?_,arcs⟩
  intro i j eq
  by_contra ne
  have bad : ∃ l<k, ∃w : Fin (l+1)→X,∀s,R (w s) (w (s+1)) := by
    rcases lt_or_gt_of_ne ne with lt|gt
    · exact shorter_arc v arcs lt eq
    · exact shorter_arc v arcs gt eq.symm
  obtain ⟨l,lt,lives⟩ := bad
  exact (Nat.find_min h lt) lives

/-- Section 4.2. Every local directed closed walk contains a locally directed
closed walk visiting each original vertex at most twice. -/
theorem closed_walk_twice {V : Type*} (G : LocalGraph V) (h : G.AlternatingClosed) :
    ∃ (k : ℕ) (v : Fin (k+1)→V) (outgoing incoming : Fin (k+1)→Bool),
      (∀i,0<G.mult (v i,outgoing i) (v (i+1),incoming i)) ∧ (∀i,incoming i≠outgoing (i+1)) ∧
      ∀u,(univ.filter fun i=>v i=u).card≤2 := by
  obtain ⟨k,w,inj,arcs⟩ := simple_cycle_of_closed (G.alternating_iff_double.mp h)
  refine ⟨k,fun i=>(w i).1,fun i=>(w i).2,fun i=>!(w (i+1)).2,arcs,?_,?_⟩
  · intro i
    change (!(w (i+1)).2)≠(w (i+1)).2
    cases (w (i+1)).2 <;> decide
  · intro u
    let S := univ.filter fun i=>(w i).1=u
    let label (x : S) := (w x.val).2
    have inject : Function.Injective label := by
      intro x y eq
      have hx := (mem_filter.mp x.prop).2
      have hy := (mem_filter.mp y.prop).2
      exact Subtype.ext (inj (Prod.ext (hx.trans hy.symm) eq))
    simpa only [Fintype.card_coe,Fintype.card_bool,S] using Fintype.card_le_of_injective label inject

end EdgeInducibility.LocalGraph
