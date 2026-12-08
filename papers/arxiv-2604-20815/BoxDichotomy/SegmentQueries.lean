import BoxDichotomy.SegmentStream
import BoxDichotomy.SweepCount
import Mathlib.Tactic.Linarith

namespace BoxDichotomy
open Finset Sweep
open scoped Classical
noncomputable section
variable {H V : Type*} [Fintype H] [Fintype V]

def crossing (hLo hHi hY : H→ℝ) (vLo vHi vX : V→ℝ) (h : H) (v : V) :=
  hLo h≤vX v ∧ vX v≤hHi h ∧ vLo v≤hY h ∧ hY h≤vHi v

/-- Turn horizontal segments into consecutive range queries among the verticals live
at that height. The proof keeps one distinct label for every segment occurrence. -/
theorem segment_queries (hLo hHi hY : H→ℝ) (vLo vHi vX : V→ℝ) (t : ℕ)
    (free : BipFree (crossing hLo hHi hY vLo vHi vX) t)
    (allocation : ∀ (A : ℕ→Finset (Fin (Fintype.card V))),A 0=∅→
      (∀k<2*Fintype.card V,∃v,∀w,w≠v→(w∈A (k+1) ↔ w∈A k))→
      Nonempty (Sweep.Cover A (2*Fintype.card V) t)) :
    (∑h,(univ.filter (crossing hLo hHi hY vLo vHi vX h)).card)≤27*t*(Fintype.card H+Fintype.card V) := by
  classical
  obtain ⟨e,order⟩ := Cover.ranked vX
  obtain ⟨A,time,empty,updates,stop,active⟩ := endpoint_stream (fun i=>vLo (e i)) (fun i=>vHi (e i))
  obtain ⟨cert⟩ := allocation A empty updates
  let Q (h : H) := univ.filter fun i=>hLo h≤vX (e i) ∧ vX (e i)≤hHi h
  have convex (h : H) : ConvexRange (Q h) := by
    intro i j k first last ij jk
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp first).2.1.trans (order ij),
      (order jk).trans (mem_filter.mp last).2.2⟩
  let hits (h : H) := A (time (hY h))∩Q h
  let E := crossing hLo hHi hY vLo vHi vX
  have read (h : H) (v : Fin (Fintype.card V)) : v∈hits h ↔ E h (e v) := by
    simp only [hits,mem_inter,active,Q,mem_filter,mem_univ,true_and,E,crossing]
    tauto
  have count (h : H) : (hits h).card=(univ.filter (E h)).card := by
    have eq : (hits h).map e.toEmbedding=univ.filter (E h) := by
      ext v
      simp only [mem_map_equiv,read,Equiv.apply_symm_apply,mem_filter,mem_univ,true_and]
    simpa only [card_map] using congrArg Finset.card eq
  have no : BipFree (fun h v=>v∈hits h) t := by
    rintro ⟨S,W,s,w,all⟩
    apply free
    refine ⟨S,W.map e.toEmbedding,s,by simpa using w,?_⟩
    intro h hh v hv
    obtain ⟨i,mem,rfl⟩ := mem_map.mp hv
    exact (read h i).mp (all h hh i mem)
  have bound := sweep_count cert (fun h=>time (hY h)) Q (fun h=>stop (hY h)) convex no
  change (∑h,(hits h).card)≤_ at bound
  simp only [count] at bound
  apply bound.trans
  nlinarith only [Nat.zero_le (t*Fintype.card H),Nat.zero_le (t*Fintype.card V)]

end
end BoxDichotomy
