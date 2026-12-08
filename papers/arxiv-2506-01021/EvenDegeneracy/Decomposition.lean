import EvenDegeneracy.Stars.TotalObservation
import Mathlib.Combinatorics.SimpleGraph.Clique

namespace EvenDegeneracy
open Finset Random Stars
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [LinearOrder V]

private theorem induced_parity (G : SimpleGraph V) (S : Finset V) :
    parity (encode G) (internal S)=((G.induce (S:Set V)).edgeFinset.card:Bit) := by
  rw [parity_internal_card,decodeInside_eq,show decode (encode G)=G from (edgeCoordinates V).right_inv G]
  congr! 4

theorem Eliminates.preserves_parity (G : SimpleGraph V) {S T : Finset V} (rem : Eliminates G S T) :
    parity (encode G) (internal S)=parity (encode G) (internal T) := by
  induction rem with
  | refl => rfl
  | @step S T v mem legal _ ih =>
    rw [Side.internal_step mem,←ih]
    have star := parity_star_degree S (encode G) v
    rw [show decode (encode G)=G from (edgeCoordinates V).right_inv G] at star
    rw [star,ZMod.natCast_eq_zero_iff_even.mpr legal,zero_add]

/-- A sequence of nested vertex sets ending at the empty set. Each step starts
with an even number of induced edges and deletes an independent set. -/
inductive EvenDecomposition (G : SimpleGraph V) : Finset V → Prop
  | empty : EvenDecomposition G ∅
  | step {S T : Finset V} (subset : T⊆S) (even : Even ((G.induce (S:Set V)).edgeFinset.card))
      (independent : G.IsIndepSet ((S\T : Finset V) : Set V)) (tail : EvenDecomposition G T) :
      EvenDecomposition G S

omit [Fintype V] [LinearOrder V] in
private theorem short_independent (G : SimpleGraph V) (T : Finset V) (short : T.card≤2)
    (even : Even ((G.induce (T:Set V)).edgeFinset.card)) : G.IsIndepSet (T:Set V) := by
  let H := G.induce (T:Set V)
  have c := H.card_edgeFinset_le_card_choose_two
  have k : (Fintype.card (↥(T:Set V))).choose 2≤1 := (Nat.choose_le_choose 2 (by simpa using short)).trans (by decide : (2:ℕ).choose 2≤1)
  change Even H.edgeFinset.card at even
  have zero : H.edgeFinset=∅ := Finset.card_eq_zero.mp (by obtain ⟨j,hj⟩ := even; omega)
  intro u hu v hv _ adj
  let a : T := ⟨u,hu⟩
  let b : T := ⟨v,hv⟩
  have hm : Sym2.mk a b∈H.edgeFinset := SimpleGraph.mem_edgeFinset.mpr (show H.Adj a b from adj)
  rw [zero] at hm
  exact notMem_empty _ hm

private theorem decompose_from (G : SimpleGraph V) {S T : Finset V} (run : Eliminates G S T)
    (small : T.card≤2) (zero : parity (encode G) (internal S)=0) : EvenDecomposition G S := by
  have even {R : Finset V} (h : parity (encode G) (internal R)=0) : Even ((G.induce (R:Set V)).edgeFinset.card) :=
    ZMod.natCast_eq_zero_iff_even.mp ((induced_parity G R).symm.trans h)
  induction run with
  | refl =>
    exact .step (empty_subset _) (even zero) (by simpa using short_independent _ _ small (even zero)) .empty
  | @step S T v mem legal _ ih =>
    have one : Eliminates G S (S.erase v) := .step v mem legal (.refl _)
    apply EvenDecomposition.step (erase_subset ..) (even zero) _ (ih small ((one.preserves_parity G).symm.trans zero))
    have eq : S\S.erase v={v} := by ext u; simp only [mem_sdiff,mem_erase,mem_singleton]; grind
    rw [eq]
    simp [SimpleGraph.isIndepSet_iff]

/-- Section 1. An even-degenerate graph with an even number of edges is
even-decomposable. The last at most two vertices span no edges. -/
theorem evenDecomposable_of_even (G : SimpleGraph V) (degenerate : EvenDegenerate G)
    (even : Even G.edgeFinset.card) : EvenDecomposition G univ := by
  obtain ⟨T,small,run⟩ := degenerate
  apply decompose_from G run small
  have eq : internal (univ : Finset V)=univ := by ext e; simp [internal]
  rw [eq,parity,total_encoded]
  exact ZMod.natCast_eq_zero_iff_even.mpr even

omit [Fintype V] in
private theorem independent_eliminates (G : SimpleGraph V) (S : Finset V)
    (indep : G.IsIndepSet (S:Set V)) : Eliminates G S ∅ := by
  induction S using Finset.induction_on with
  | empty => exact .refl _
  | @insert v T fresh ih =>
    have no : T.filter (G.Adj v)=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro w hw
      obtain ⟨mem,adj⟩ := mem_filter.mp hw
      exact indep (mem_insert_self ..) (mem_insert_of_mem mem) adj.ne adj
    apply Eliminates.step v (mem_insert_self ..)
    · rw [neighborCount_insert_self]
      simp [neighborCount,no]
    · rw [erase_insert fresh]
      apply ih
      intro a ha b hb ne
      exact indep (mem_insert_of_mem ha) (mem_insert_of_mem hb) ne

/-- With even edge count the at-most-two-vertex remainder can also be cleared
by legal single-vertex deletions. With odd edge count it consists of one edge. -/
theorem terminal_edges (G : SimpleGraph V) {T : Finset V} (short : T.card≤2) (run : Eliminates G univ T) :
    (Even G.edgeFinset.card → Eliminates G univ ∅) ∧
    (Odd G.edgeFinset.card → (G.induce (T:Set V)).edgeFinset.card=1) := by
  have eq := run.preserves_parity G
  have full : internal (univ : Finset V)=univ := by ext e; simp [internal]
  rw [full,induced_parity,parity,total_encoded] at eq
  constructor
  · intro even
    exact run.trans (independent_eliminates _ _ (short_independent _ _ short
      (ZMod.natCast_eq_zero_iff_even.mp (eq.symm.trans (ZMod.natCast_eq_zero_iff_even.mpr even)))))
  · intro odd
    have cap := (G.induce (T:Set V)).card_edgeFinset_le_card_choose_two
    have one : (Fintype.card (↥(T:Set V))).choose 2≤1 :=
      (Nat.choose_le_choose 2 (by simpa using short)).trans (by decide : (2:ℕ).choose 2≤1)
    have ne : (G.induce (T:Set V)).edgeFinset.card≠0 := by
      intro zero
      have e : Even G.edgeFinset.card := ZMod.natCast_eq_zero_iff_even.mp (by simpa [zero] using eq)
      exact (Nat.not_even_iff_odd.mpr odd) e
    omega

end
end EvenDegeneracy
