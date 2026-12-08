import BrownErdosSos.CycleRealization
import BrownErdosSos.IncidenceCount

namespace BrownErdosSos
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} {F H : Graph V} {d t k z : ℕ}

abbrev Mark (V : Type*) (t : ℕ) := {q : Finset V // q.card=t}

def Crossings.marks (A : Crossings F t) : Finset (Mark V t) :=
  (shadow F t∪A.sets).subtype (fun q=>q.card=t)

theorem Crossings.mark_iff (A : Crossings F t) (q : Mark V t) :
    q∈A.marks ↔ q.val∈shadow F t ∨ q.val∈A.sets := mem_subtype.trans mem_union

theorem Crossings.carrier (A : Crossings F t) {q : Mark V t} (h : q∈A.marks) :
    Nonempty (Supported t F q.val) := by
  rcases (A.mark_iff q).mp h with sh|cross
  · exact ⟨(supported_shadow sh).choose⟩
  · exact ⟨A.supported cross⟩

theorem Crossings.marks_count (A : Crossings F t) : A.marks.card=(shadow F t).card+A.sets.card := by
  have full : ∀q∈shadow F t∪A.sets,q.card=t := by
    intro q h
    rcases mem_union.mp h with sh|cross
    · obtain ⟨_,_,_,size⟩ := mem_shadow.mp sh; exact size
    · exact A.arity q cross
  rw [marks,card_subtype,filter_true_of_mem full,card_union_of_disjoint]
  exact disjoint_left.mpr (fun _ h h'=>A.outside _ h' h)

variable (C : Components H t) (A : (i : C.parts)→Crossings i.val t)
abbrev Marked (i : C.parts) (x : Mark V t) := x∈(A i).marks

private theorem no_ordered_cycle [NeZero z] (ring : IncidenceCycle (Marked C A) z) (hz : 2≤z)
    (un : Uniform H (d+t)) (hk : 0<k) (free : Free H (d*k+t) k) (clean : Clean H d t k)
    (start : ∃S : Supported t (ring.row 0).val (ring.mark 1).val,S.edges.card<(ring.row 0).val.card) :
    False := by
  let idx := Fin.ofNat z
  let Fi (i : ℕ) := (ring.row (idx i)).val
  let p (i : ℕ) := (ring.mark (idx i)).val
  have val (i) (h : i<z) : (idx i).val=i := Nat.mod_eq_of_lt h
  have zero : idx 0=0 := rfl
  have next (i) : idx (i+1)=idx i+1 := Fin.ext (by
    change (i+1)%z=(i%z+1%z)%z
    exact Nat.add_mod ..)
  have within (i) : Fi i⊆H := C.subset (ring.row (idx i)).property
  have ends (i) : Nonempty (Supported t (Fi i) (p (i+1))) := by
    dsimp [p,Fi]; rw [next]
    exact (A _).carrier (ring.outgoing _)
  apply closed_cycle_impossible (F:=Fi) (p:=p) hz hk free clean (fun i _=>within i)
    (fun i _=>C.connected _ (ring.row (idx i)).property) (fun i _=>un.mono (within i))
  · intro i j lt hi
    apply C.apart (ring.row (idx i)).property (ring.row (idx j)).property
    intro eq
    have ij := congrArg Fin.val (ring.row.injective (Subtype.ext eq))
    rw [val i (lt.trans hi),val j hi] at ij; omega
  · exact fun i _=>((A _).carrier (ring.incoming (idx i))).some
  · intro i _
    let S := (ends i).some
    exact S.contains.trans (vertices_mono S.inside)
  · exact fun i _=>(ring.mark (idx i)).property
  · exact start
  · change (ring.mark (idx z)).val=(ring.mark (idx 0)).val
    rw [zero,show idx z=0 from Fin.ext (Nat.mod_self _)]
  · intro eq
    have ij := congrArg Fin.val (ring.mark.injective (Subtype.ext eq))
    rw [val 0 (by omega),val (z-1) (by omega)] at ij; omega

/-- The auxiliary component/mark graph of Theorem 2.4 is a forest. -/
theorem component_forest (un : Uniform H (d+t)) (hk : 0<k)
    (free : Free H (d*k+t) k) (clean : Clean H d t k) : (incidenceGraph (Marked C A)).IsAcyclic := by
  by_contra bad
  obtain ⟨z,hz,more⟩ := exists_incidenceCycle_of_not_acyclic bad
  letI : NeZero z := ⟨by omega⟩
  obtain ⟨ring⟩ := more
  have zo : (0:Fin z)≠1 := by
    intro eq
    have val := congrArg Fin.val eq
    change 0=1%z at val; rw [Nat.mod_eq_of_lt (by omega)] at val; omega
  have big : ∃i,1<(ring.row i).val.card := by
    by_contra! small
    have only (i : Fin z) {q : Mark V t} (mark : Marked C A (ring.row i) q) :
        q.val∈shadow (ring.row i).val t := by
      rcases ((A _).mark_iff _).mp mark with h|h
      · exact h
      · have count := (A (ring.row i)).count
        have pos := card_pos.mpr ⟨_,h⟩
        have cap := small i
        omega
    have l : (ring.mark 1).val∈shadow (ring.row 0).val t := only 0 (by simpa using ring.outgoing 0)
    have r := only 1 (ring.incoming 1)
    exact disjoint_left.mp (C.shadow_apart (ring.row 0).property (ring.row 1).property
      (fun eq=>zo (ring.row.injective (Subtype.ext eq)))) l r
  obtain ⟨i,large⟩ := big
  let M := ring.rotate i
  let F := (M.row 0).val
  have cap : 1<F.card := by simpa [F,M,IncidenceCycle.rotate] using large
  have out : Marked C A (M.row 0) (M.mark 1) := by simpa using M.outgoing 0
  by_cases sh : (M.mark 1).val∈shadow F t
  · obtain ⟨S,one⟩ := supported_shadow sh
    exact no_ordered_cycle C A M hz un hk free clean ⟨S,by simpa [one] using cap⟩
  let S := ((A _).carrier out).some
  by_cases room : S.edges.card<F.card
  · exact no_ordered_cycle C A M hz un hk free clean ⟨S,room⟩
  have small := S.small
  have count := (A (M.row 0)).count
  have tight : (A (M.row 0)).sets.card=1 := by change _+1=F.card at count; omega
  have first : (M.mark 0).val∈shadow F t := by
    rcases ((A _).mark_iff _).mp (M.incoming 0) with h|h
    · exact h
    have other := (((A _).mark_iff _).mp out).resolve_left sh
    have two := one_lt_card.mpr ⟨_,h,_,other,fun eq=>zo (M.mark.injective (Subtype.ext eq))⟩
    omega
  obtain ⟨T,one⟩ := supported_shadow first
  apply no_ordered_cycle C A M.reverse hz un hk free clean
  have transport (a b : Fin z) (ha : a=0) (hb : b=0) :
      ∃ S : Supported t (M.row a).val (M.mark b).val,S.edges.card<(M.row a).val.card := by
    subst a; subst b
    exact ⟨T,by simpa [one] using cap⟩
  exact transport (-0) (-1+1) (neg_zero) (neg_add_cancel _)

end
end BrownErdosSos
