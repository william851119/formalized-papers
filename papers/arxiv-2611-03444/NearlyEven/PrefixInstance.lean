import NearlyEven.PrefixLaw
import NearlyEven.PrefixGeometry
import NearlyEven.FirstPair

namespace NearlyEven.Prefix
open Finset EvenDegeneracy EvenDegeneracy.Random
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] [LinearOrder V] {a b : V} {p : ℝ}

omit [Fintype V] [LinearOrder V] in
theorem edgeBit_decode (x : Pair V→Bit) (a b : V) (ab : a≠b) :
    edgeBit (decode x) a b=x (pair a b ab) := by
  have test : (decode x).Adj a b ↔ x (pair a b ab)=1 := decode_edge x (pair a b ab)
  rcases bit_cases (x (pair a b ab)) with h|h <;> simp [edgeBit,test,h]

theorem observed_edge (u : firstStar a→Bit) (v : {e : Pair V // e∉firstStar a}→Bit) {w : V} (aw : a≠w) :
    edgeBit (decode (merge (firstStar a) u v)) a w=starBit a u w := by
  rw [edgeBit_decode _ _ _ aw]
  exact (merge_inside _ u v (firstEdge a w aw)).trans (by simp [starBit,aw])

/-- If the first edge has the parity of the whole graph, a failed graph
is witnessed by the labeled instance on the vertices left after that pair. -/
theorem failure_witness (ab : a≠b) (hp : 0≤p) (hq : p≤1) (u : firstStar a→Bit)
    (v : {e : Pair V // e∉firstStar a}→Bit)
    (bad : ¬EvenDegenerate (decode (merge (firstStar a) u v)))
    (matchBit : stateParity (decode (merge (firstStar a) u v)) univ (fun _=>0)=starBit a u b) :
    (emptyInstance (remaining a b) p hp hq (fun w=>starBit a u w.val)).fails (tape ab u v) := by
  let S := remaining a b
  let J := emptyInstance S p hp hq (fun w=>starBit a u w.val)
  let ω := tape ab u v
  let x := merge (firstStar a) u v
  let G := decode x
  let H := J.graph ω
  let l := J.labels ω ∅
  let L := labelAfter G (fun _=>0) {a,b}
  let e : ↥S ↪ V := Function.Embedding.subtype (·∈S)
  have vertices : (univ : Finset ↥S).map e=S := by ext z; simp [e]
  have adj (w z : S) : H.Adj w z ↔ G.Adj w.val z.val := by
    change (if w∈(∅:Finset ↥S) ∧ z∈(∅:Finset ↥S) then (⊥ : SimpleGraph ↥S).Adj w z else (decode (fun t=>ω (.inl t))).Adj w z) ↔ _
    simp only [notMem_empty,false_and,if_false]
    by_cases eq : w=z
    · subst z; simp
    let f := pair w z eq
    let g := pair w.val z.val (fun h=>eq (Subtype.ext h))
    change f.val∈(decode (fun s=>ω (.inl s))).edgeSet ↔ g.val∈(decode x).edgeSet
    rw [decode_edge,decode_edge]
    have id : (freshCoordinates ab (.inl f)).val=g := rfl
    change v (freshCoordinates ab (.inl f))+0=1 ↔ x g=1
    rw [add_zero,←id]
    exact iff_of_eq (congrArg (·=1) (merge_outside (firstStar a) u v _ (freshCoordinates ab (.inl f)).prop).symm)
  have labels (w : S) : l w = L w.val := by
    have w1 := (mem_remaining.mp w.prop).1.symm
    have w2 := (mem_remaining.mp w.prop).2.symm
    have left := observed_edge u v w1
    have right : edgeBit G b w.val=v (freshCoordinates ab (.inr w)) :=
      (edgeBit_decode x b w.val w2).trans (merge_outside _ _ _ _ (freshCoordinates ab (.inr w)).prop)
    change (if w∈(∅:Finset ↥S) then 1 else labelAfter H (fun z=>ω (.inr z)) (∅\∅) w)=_
    simp only [notMem_empty,if_false,sdiff_empty,labelAfter_empty]
    change v (freshCoordinates ab (.inr w))+starBit a u w.val=L w.val
    change edgeBit G a w.val=starBit a u w.val at left
    simp [L,labelAfter,ab,edgeBit_comm G w.val a,edgeBit_comm G w.val b,left,right,add_comm]
  refine ⟨∅,by simp [emptyInstance],?_⟩
  change stateParity H (∅∪univ) l=0 ∧ ¬Good H (∅∪univ) l
  rw [empty_union]
  constructor
  · rw [map_parity e G H adj univ l L (fun w _=>labels w),vertices]
    have h := pair_parity G ab
    change stateParity G univ _=starBit a u b at matchBit
    rw [matchBit,show edgeBit G a b=starBit a u b from observed_edge u v ab] at h
    exact (add_eq_left.mp h.symm)
  · rintro ⟨final,done⟩
    apply bad
    apply evenDegenerate_of_good_pair G ab
    obtain ⟨O,transfer⟩ := map_run e G H adj done (L:=L) (fun w _=>labels w)
    refine ⟨O,?_⟩
    rw [map_empty,vertices] at transfer
    convert transfer using 2
    rfl

end
end NearlyEven.Prefix
