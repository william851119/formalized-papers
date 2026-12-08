import BoxDichotomy.CoverRanges

namespace BoxDichotomy.Sweep
open Finset
open scoped Classical
noncomputable section
variable {n : ℕ}

/-- Insert the bottom endpoints before queries at the same height and erase
the top endpoints afterwards, so endpoint intersections count. -/
def eventKey (lo hi : Fin n→ℝ) (z : Fin n×Bool) : ℝ ×ₗ Bool :=
  toLex (if z.2 then hi z.1 else lo z.1,z.2)

private theorem bottom_le (lo hi : Fin n→ℝ) (v : Fin n) (y : ℝ) :
    eventKey lo hi (v,false)≤toLex (y,false) ↔ lo v≤y := by
  simp [eventKey,Prod.Lex.toLex_le_toLex']

private theorem top_le (lo hi : Fin n→ℝ) (v : Fin n) (y : ℝ) :
    eventKey lo hi (v,true)≤toLex (y,false) ↔ hi v<y := by
  simp [eventKey,Prod.Lex.toLex_le_toLex]

theorem endpoint_stream (lo hi : Fin n→ℝ) :
    ∃ (A : ℕ→Finset (Fin n)) (time : ℝ→ℕ),
      A 0=∅ ∧ (∀k<2*n,∃ v : Fin n,∀w,w≠v→(w∈A (k+1) ↔ w∈A k)) ∧
      (∀y,time y≤2*n) ∧ ∀ y v,v∈A (time y) ↔ lo v≤y ∧ y≤hi v := by
  obtain ⟨e,sorted⟩ := BoxDichotomy.Cover.ranked (eventKey lo hi)
  let N := Fintype.card (Fin n×Bool)
  have len : N=2*n := by simp [N,Fintype.card_prod,Nat.mul_comm]
  let pos (v : Fin n) (s : Bool) := (e.symm (v,s)).val
  let A (k : ℕ) := univ.filter fun v=>pos v false < k ∧ k≤pos v true
  let time (y : ℝ) := (univ.filter (fun j : Fin N=>eventKey lo hi (e j)≤toLex (y,false))).card
  have read (v : Fin n) (s : Bool) (y : ℝ) : pos v s < time y ↔ eventKey lo hi (v,s)≤toLex (y,false) := by
    have h := BoxDichotomy.Cover.initial (fun j : Fin N=>eventKey lo hi (e j)≤toLex (y,false))
      (fun le hj=>(sorted le).trans hj) (e.symm (v,s))
    rw [Equiv.apply_symm_apply] at h
    convert h.symm using 2
    unfold time
    congr 1
    ext j
    simp
  refine ⟨A,time,by simp [A],?_,?_,?_⟩
  · intro k hk
    let i : Fin N := ⟨k,len ▸ hk⟩
    refine ⟨(e i).1,fun w different=>?_⟩
    have away (s : Bool) : pos w s≠k := by
      intro eq
      have same : e.symm (w,s)=i := Fin.ext eq
      exact different (congrArg Prod.fst ((e.apply_symm_apply (w,s)).symm.trans (congrArg e same)))
    simp only [A,mem_filter,mem_univ,true_and]
    have := away false
    have := away true
    omega
  · intro y
    rw [←len]
    exact (card_le_univ _).trans_eq (Fintype.card_fin N)
  · intro y v
    simp only [A,mem_filter,mem_univ,true_and,←not_lt (a:=pos v true) (b:=time y),read,bottom_le,top_le,not_lt]

end
end BoxDichotomy.Sweep
