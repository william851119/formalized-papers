import NearlyEven.Basic

namespace NearlyEven
open Finset EvenDegeneracy EvenDegeneracy.Random
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] (G : SimpleGraph V)

private theorem prefix_flip {D : Finset V} {v : V} (newv : v∉D) :
    flip G (labelAfter G (fun _=>0) D) v=labelAfter G (fun _=>0) (insert v D) := by
  funext w
  simp [flip,labelAfter,sum_insert newv,add_comm]

omit [DecidableEq V] in
private theorem prefix_zero (D : Finset V) (v : V) :
    labelAfter G (fun _=>0) D v=0 ↔ Even (neighborCount G D v) := by
  simp only [labelAfter,zero_add,sum_edges,ZMod.natCast_eq_zero_iff_even]

private theorem suffix_even (L P : List V) (valid : EvenOrder G (L++P)) : EvenOrder G P := by
  induction L with
  | nil => exact valid
  | cons v L ih => exact ih valid.2

private theorem good_empty_or_step {S : Finset V} {labels : V→Bit} (h : Good G S labels) :
    S=∅ ∨ ∃v∈S,labels v=0 ∧ Good G (S.erase v) (flip G labels v) := by
  obtain ⟨out,run⟩ := h
  cases run with
  | refl => exact Or.inl rfl
  | step v mem legal rest => exact Or.inr ⟨_,mem,legal,_,rest⟩

private theorem good_to_order (S : Finset V) (P : List V) (dis : Disjoint S P.toFinset)
    (valid : EvenOrder G P) (good : Good G S (labelAfter G (fun _=>0) P.toFinset)) :
    ∃L : List V,L.Nodup ∧ L.toFinset=S ∧ EvenOrder G (L.reverse++P) := by
  induction hn : S.card using Nat.strong_induction_on generalizing S P with
  | h n ih =>
    rcases good_empty_or_step G good with rfl|⟨v,hv,legal,rest⟩
    · exact ⟨[],by simp,by simp,valid⟩
    · have fresh : v∉P.toFinset := disjoint_left.mp dis hv
      have dis' : Disjoint (S.erase v) (v::P).toFinset := by
        apply disjoint_left.mpr
        intro w hw
        rw [List.toFinset_cons,mem_insert]
        exact not_or.mpr ⟨(mem_erase.mp hw).1, disjoint_left.mp dis (mem_of_mem_erase hw)⟩
      have valid' : EvenOrder G (v::P) := ⟨fun _=>(prefix_zero G _ _).mp legal,valid⟩
      rw [prefix_flip G fresh] at rest
      obtain ⟨L,unique,eq,order⟩ := ih _ ((card_erase_lt_of_mem hv).trans_le hn.le) _ (v::P) dis' valid'
        (by simpa only [List.toFinset_cons] using rest) rfl
      have absent : v∉L := by rw [←List.mem_toFinset,eq]; exact notMem_erase v S
      exact ⟨v::L,List.nodup_cons.mpr ⟨absent,unique⟩,by rw [List.toFinset_cons,eq,insert_erase hv],
        by simpa only [List.reverse_cons,List.append_assoc,List.singleton_append] using order⟩

private theorem order_to_good (L P : List V) (unique : L.Nodup) (dis : Disjoint L.toFinset P.toFinset)
    (plen : 2≤P.length) (order : EvenOrder G (L.reverse++P)) :
    Good G L.toFinset (labelAfter G (fun _=>0) P.toFinset) := by
  induction L generalizing P with
  | nil => exact ⟨_,.refl ..⟩
  | cons v L ih =>
    have cont : EvenOrder G (L.reverse++v::P) := by
      simpa only [List.reverse_cons,List.append_assoc,List.singleton_append] using order
    have legal := (prefix_zero G P.toFinset v).mpr ((suffix_even G _ _ cont).1 plen)
    obtain ⟨newv,nd⟩ := List.nodup_cons.mp unique
    have nl : v∉L.toFinset := by simpa using newv
    rw [List.toFinset_cons] at dis ⊢
    have fresh := disjoint_left.mp dis (mem_insert_self v _)
    have next : Disjoint L.toFinset (v::P).toFinset := by
      rw [List.toFinset_cons,disjoint_insert_right]
      exact ⟨nl,dis.mono_left (subset_insert v _)⟩
    obtain ⟨out,rest⟩ := ih (v::P) nd next (by simp; omega) cont
    refine ⟨out,.step v (mem_insert_self ..) legal ?_⟩
    simpa only [erase_insert nl,prefix_flip G fresh,List.toFinset_cons] using rest

/-- A completion after the prescribed first pair a,b. In the reversed
ordering used by EvenOrder those two vertices appear last, as b,a. -/
theorem good_after_pair_iff [Fintype V] {a b : V} (ne : a≠b) :
    Good G (univ\{a,b}) (labelAfter G (fun _=>0) {a,b}) ↔
    ∃L : List V,(L.reverse++[b,a]).Nodup ∧ L.toFinset=univ\{a,b} ∧
      EvenOrder G (L.reverse++[b,a]) := by
  let P := [b,a]
  have vertices : P.toFinset=({a,b}:Finset V) := by simp [P,pair_comm]
  have dis : Disjoint (univ\{a,b}) P.toFinset := by rw [vertices]; exact disjoint_sdiff_self_left
  have valid : EvenOrder G P := by simp [P,EvenOrder]
  constructor
  · intro h
    obtain ⟨L,nd,eq,order⟩ := good_to_order G _ P dis valid (vertices ▸ h)
    refine ⟨L,List.nodup_append.mpr ⟨List.nodup_reverse.mpr nd,by simp [ne.symm],?_⟩,eq,order⟩
    intro x hx y hy same
    subst y
    have xl : x∈L.toFinset := by simpa using hx
    have xab : x∈({a,b}:Finset V) := by simpa [or_comm] using hy
    rw [eq] at xl
    exact (mem_sdiff.mp xl).2 xab
  · rintro ⟨L,unique,eq,order⟩
    have nd := List.nodup_reverse.mp (List.nodup_append.mp unique).1
    have done := order_to_good G L P nd (eq ▸ dis) (by simp [P]) order
    simpa only [eq,vertices] using done

theorem evenDegenerate_of_good_pair [Fintype V] {a b : V} (ne : a≠b)
    (good : Good G (univ\{a,b}) (labelAfter G (fun _=>0) {a,b})) : EvenDegenerate G := by
  obtain ⟨L,unique,eq,order⟩ := (good_after_pair_iff G ne).mp good
  apply (evenDegenerateOn_iff_order G univ).mpr
  refine ⟨L.reverse++[b,a],unique,?_,order⟩
  ext v
  simp [eq]
  tauto

end
end NearlyEven
