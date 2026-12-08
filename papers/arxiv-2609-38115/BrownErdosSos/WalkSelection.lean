import BrownErdosSos.DiamondWalk

namespace BrownErdosSos.EvenUpper
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} {H : Graph V} {d t z a b g : ℕ}

structure Selection (W : DiamondWalk H t z) (d a b g : ℕ) where
  family : ℕ→Graph V
  sub : ∀i,a≤i → i<b → family i⊆W.piece i
  main : ∀i,a≤i → i<b → (W.run i).main⊆family i
  tight : ∀i,a≤i → i<b → (vertices (family i)).card≤d*(family i).card+t
  sum : segment (fun i=>(family i).card) a b=g

variable (W : DiamondWalk H t z)

theorem select_interval (un : Uniform H (d+t)) (bz : b≤z)
    (lo : segment W.half a b+(b-a)≤g) (hi : g≤2*segment W.half a b) :
    Nonempty (Selection W d a b g) := by
  have lower : ∑i∈Ico a b,(W.half i+1)≤g := by
    simpa only [sum_add_distrib,sum_const,Nat.card_Ico,Nat.nsmul_eq_mul,Nat.mul_one,segment] using lo
  have upper : g≤∑i∈Ico a b,2*W.half i := by simpa only [← mul_sum,segment] using hi
  obtain ⟨f,rangeF,total⟩ := choose_sum (Ico a b) _ _ (fun i hi'=>by
    have := W.half_pos i ((mem_Ico.mp hi').2.trans_le bz); omega) lower upper
  have obtainF (i : ↥(Ico a b)) : ∃ B : Graph V,B⊆W.piece i ∧ B.card=f i ∧
      (vertices B).card≤d*(f i)+t ∧ (W.run i).main⊆B := by
    have iz := (mem_Ico.mp i.property).2.trans_le bz
    obtain ⟨l,r⟩ := rangeF i i.property
    rw [← W.main_card i iz] at l
    rw [← W.piece_card i iz] at r
    have pos := (W.legal i iz).sizes.1
    obtain ⟨B,sub,size,span,core⟩ := claim2_9_two (W.legal i iz) un (by omega) r
    exact ⟨B,sub,size,span,core l⟩
  choose U spec using obtainF
  let A (i : ℕ) := if h : i∈Ico a b then U ⟨i,h⟩ else ∅
  have info (i) (ai : a≤i) (ib : i<b) := spec ⟨i,mem_Ico.mpr ⟨ai,ib⟩⟩
  have card (i) (ai : a≤i) (ib : i<b) : (A i).card=f i := by
    simpa only [A,dif_pos (mem_Ico.mpr ⟨ai,ib⟩)] using (info i ai ib).2.1
  refine ⟨⟨A,?_,?_,?_,(segment_congr card).trans total⟩⟩
  · intro i ai ib; simpa only [A,dif_pos (mem_Ico.mpr ⟨ai,ib⟩)] using (info i ai ib).1
  · intro i ai ib; simpa only [A,dif_pos (mem_Ico.mpr ⟨ai,ib⟩)] using (info i ai ib).2.2.2
  · intro i ai ib; rw [card i ai ib]; simpa only [A,dif_pos (mem_Ico.mpr ⟨ai,ib⟩)] using (info i ai ib).2.2.1

theorem batch_in (bz : b≤z) {U : ℕ→Graph V} (sub : ∀ i,a≤i → i<b → U i⊆W.piece i) :
    batch U a b⊆W.total := batch_sub (Nat.zero_le a) bz sub

theorem batch_cap (ab : a<b) (bz : b≤z) {U : ℕ→Graph V}
    (core : ∀ i,a≤i → i<b → (W.run i).main⊆U i)
    (tight : ∀i,a≤i → i<b → (vertices (U i)).card≤d*(U i).card+t) :
    (vertices (batch U a b)).card≤d*segment (fun i=>(U i).card) a b+t :=
  batch_span (p:=W.mark) ab tight (fun i _ ib=>W.arity i (by omega))
    (fun i ai ib=>(W.incoming i (by omega)).trans (vertices_mono (core i ai ib)))
    (fun i ai ib=>(W.outgoing i (by omega)).trans (vertices_mono (core i ai ib)))

theorem single_realizes (un : Uniform H (d+t)) {i} (iz : i<z) (pos : 0<g) (hi : g≤2*W.half i) :
    Realizes W.total d t g := by
  rw [← W.piece_card i iz] at hi
  exact realize_mono (batch_mem (Nat.zero_le i) iz) ((W.legal i iz).all_growth.realizes
    (un.mono (W.legal i iz).inside) pos hi)

theorem selection_realizes (U : Selection W d a b g) (ab : a<b) (bz : b≤z) (pos : 0<g)
    (dis : ∀i j,a≤i → i<j → j<b → Disjoint (U.family i) (U.family j)) :
    Realizes W.total d t g := by
  exact ⟨pos,_,batch_in W bz U.sub,(batch_card dis).trans U.sum,
    by simpa only [U.sum] using batch_cap W ab bz U.main U.tight⟩

theorem sum_piece_card (bz : b≤z) : segment (fun i=>(W.piece i).card) a b=2*segment W.half a b :=
  (segment_congr (fun i _ ib=>W.piece_card i (ib.trans_le bz))).trans (mul_sum ..).symm

/-- Claim 2.11. Every positive even size in an edge-disjoint walk is realized. -/
theorem claim2_11 (un : Uniform H (d+t)) (pos : 0<g) (even : Even g)
    (hi : g≤W.total.card) (dis : ∀i j,i<j → j<z → Disjoint (W.piece i) (W.piece j)) :
    Realizes W.total d t g := by
  have full : W.total.card=2*segment W.half 0 z := (batch_card (fun i j _=>dis i j)).trans (sum_piece_card W le_rfl)
  rcases even_interval W.half_pos pos even (hi.trans_eq full) with one|fit
  · obtain ⟨i,iz,cap⟩ := one; exact single_realizes W un iz pos cap
  obtain ⟨a,b,ab,bz,lo,up⟩ := fit
  obtain ⟨U⟩ := select_interval W un bz lo up
  exact selection_realizes W U ab bz pos (fun i j ai ij jb=>(dis i j ij (by omega)).mono
    (U.sub i ai (by omega)) (U.sub j (by omega) jb))

end
end BrownErdosSos.EvenUpper
