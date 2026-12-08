import BrownErdosSos.WalkDisjoint
import BrownErdosSos.Forest
import Mathlib.Algebra.Group.Nat.Even

namespace BrownErdosSos.EvenUpper
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} {H D : Graph V} {d t k z : ℕ}

theorem even_closed_impossible (W : DiamondWalk H t z) (len : 2≤z) (hk : 0<k)
    (even : Even k) (un : Uniform H (d+t)) (free : Free H (d*k+t) k) (clean : Clean H d t k)
    (shut : W.mark z=W.mark 0) (different : W.mark 0≠W.mark (z-1)) : False := by
  have apart := corollary2_14 W un hk free clean
  have full : W.total.card=2*segment W.half 0 z :=
    (batch_card (fun i j _=>apart i j)).trans (sum_piece_card W le_rfl)
  have evenB : Even W.total.card := ⟨_,full.trans (two_mul _)⟩
  have inside : W.total⊆H := biUnion_subset.mpr (fun i hi=>(W.legal i (mem_Ico.mp hi).2).inside)
  have small : W.total.card<k := by
    by_contra! many
    obtain ⟨_,B,sub,size,span⟩ := claim2_11 W un hk even many apart
    exact span.not_gt (free B (sub.trans inside) size)
  let l := z-1
  have nz : 0<l := by dsimp [l]; omega
  have lt : l<z := by dsimp [l]; omega
  have next : l+1=z := by dsimp [l]; omega
  let A := batch W.piece 0 l
  let B := W.piece l
  have first : W.mark 0⊆vertices A := ((W.incoming 0 (by omega)).trans
    (vertices_mono (W.run 0).main_sub)).trans (vertices_mono (batch_mem (F:=W.piece) le_rfl nz))
  have last : W.mark 0⊆vertices B := by
    have hl : W.mark (l+1)⊆vertices B := (W.outgoing l lt).trans (vertices_mono (W.run l).main_sub)
    exact ((congrArg W.mark next).trans shut) ▸ hl
  have pre : W.mark l⊆vertices A := by
    have earlier := (((W.outgoing (l-1) (by omega)).trans (vertices_mono (W.run (l-1)).main_sub))).trans
      (vertices_mono (batch_mem (F:=W.piece) (a:=0) (b:=l) (Nat.zero_le (l-1)) (by omega)))
    simpa only [show l-1+1=l by omega] using earlier
  have endB := (W.incoming l lt).trans (vertices_mono (W.run l).main_sub)
  have cap : t<(vertices A∩vertices B).card := by
    have sub := subset_inter first last
    rw [← W.arity 0 (by omega)]
    apply card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨sub,?_⟩)
    intro eq
    have le : W.mark l⊆W.mark 0 := eq.symm ▸ subset_inter pre endB
    exact different (eq_of_subset_of_card_le le (by rw [W.arity l lt.le,W.arity 0 (by omega)])).symm
  have preSpan := batch_cap W nz lt.le (U:=W.piece) (fun i _ _=>(W.run i).main_sub)
    (fun i _ hi=>(W.legal i (by omega)).all_growth.span (un.mono (W.legal i (by omega)).inside))
  have preCard := batch_card (F:=W.piece) (a:=0) (b:=l) (fun i j _ ij jb=>apart i j ij (by omega))
  rw [← preCard] at preSpan
  have va : (vertices A).card≤d*A.card+t := preSpan
  have vb : (vertices B).card≤d*B.card+t := (W.legal l lt).all_growth.span (un.mono (W.legal l lt).inside)
  have both : W.total=A∪B := (congrArg (batch W.piece 0) next.symm).trans (batch_succ W.piece (Nat.zero_le l))
  have dis : Disjoint A B := disjoint_left.mpr (fun x hx hy=>by
    obtain ⟨i,hi,xi⟩ := mem_biUnion.mp hx
    exact disjoint_left.mp (apart i l (mem_Ico.mp hi).2 lt) xi hy)
  have span : (vertices W.total).card<d*W.total.card+t := by
    rw [both,vertices_union,card_union_of_disjoint dis,Nat.mul_add]
    have count := card_union_add_card_inter (vertices A) (vertices B)
    omega
  have posB := (card_pos.mpr (W.legal 0 (by omega)).all_growth.nonempty).trans_le
    (card_le_card (batch_mem (F:=W.piece) (a:=0) (b:=z) le_rfl (by omega)))
  have rb := remSize_spec hk posB
  have remainder : Even (remSize k W.total.card) := by
    have eSum := rb.2.2.symm ▸ even
    exact (Nat.even_add.mp eSum).mp (evenB.mul_left _)
  exact clean _ inside ⟨posB,small,span,claim2_11 W un rb.1 remainder rb.2.1 apart⟩

abbrev Missing (H : Graph V) (t : ℕ) := {q : Mark V t // q.val∉shadow H t}

def MarkedDiamond.leftMark (M : MarkedDiamond H t D) : Missing H t :=
  ⟨⟨M.left,M.left_candidate.size⟩,M.left_missing⟩
def MarkedDiamond.rightMark (M : MarkedDiamond H t D) : Missing H t :=
  ⟨⟨M.right,M.right_candidate.size⟩,M.right_missing⟩
def MarkedDiamond.ends (M : MarkedDiamond H t D) : Finset (Missing H t) := {M.leftMark,M.rightMark}

theorem MarkedDiamond.ends_card (M : MarkedDiamond H t D) : M.ends.card=2 :=
  card_pair (fun eq=>M.distinct (congrArg (fun q : Missing H t=>q.val.val) eq))

theorem MarkedDiamond.ends_in (M : MarkedDiamond H t D) {q : Missing H t} (mem : q∈M.ends) :
    q.val.val⊆vertices M.run.main := by
  rcases mem_insert.mp mem with rfl|h
  · exact M.left_candidate.inside
  · obtain rfl := mem_singleton.mp h
    exact M.right_candidate.inside

/-- Claim 2.15. A labelled multigraph is encoded through its incidence
graph, so parallel diamond edges would themselves give a four-cycle. -/
theorem claim2_15 (M : (D : diamonds H t)→MarkedDiamond H t D.val)
    (hk : 0<k) (even : Even k) (un : Uniform H (d+t)) (free : Free H (d*k+t) k)
    (clean : Clean H d t k) : (incidenceGraph (fun i q=>q∈(M i).ends)).IsAcyclic := by
  by_contra bad
  obtain ⟨z,len,data⟩ := exists_incidenceCycle_of_not_acyclic bad
  letI : NeZero z := ⟨by omega⟩
  obtain ⟨ring⟩ := data
  let idx := Fin.ofNat z
  have val (i) (hi : i<z) : (idx i).val=i := Nat.mod_eq_of_lt hi
  have next (i) : idx (i+1)=idx i+1 := Fin.ext (Nat.add_mod ..)
  let W : DiamondWalk H t z := {
    run i := (M (ring.row (idx i))).run
    mark i := (ring.mark (idx i)).val.val
    legal i _ := (M _).legal
    different i j ij jz := by
      rw [(M _).root_eq,(M _).root_eq]
      intro eq
      have same := congrArg Fin.val (ring.row.injective (Subtype.ext eq))
      rw [val i (by omega),val j jz] at same; omega
    arity i _ := (ring.mark (idx i)).val.property
    missing i _ := (ring.mark (idx i)).property
    incoming i _ := (M _).ends_in (ring.incoming (idx i))
    outgoing i _ := by rw [next]; exact (M _).ends_in (ring.outgoing (idx i)) }
  apply even_closed_impossible W len hk even un free clean
  · exact congrArg (fun i=>(ring.mark i).val.val) (Fin.ext (Nat.mod_self z))
  · intro eq
    have equal := congrArg Fin.val (ring.mark.injective (Subtype.ext (Subtype.ext eq)))
    change (idx 0).val=(idx (z-1)).val at equal
    rw [val 0 (by omega),val (z-1) (by omega)] at equal; omega

end
end BrownErdosSos.EvenUpper
