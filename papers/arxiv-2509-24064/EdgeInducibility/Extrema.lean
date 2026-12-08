import EdgeInducibility.CopyCounting
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Order.Lattice.Nat

namespace EdgeInducibility
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {V W U : Type*} [Fintype V] [Fintype W] [Fintype U]
variable (G : SimpleGraph V) {H : SimpleGraph W} {K : SimpleGraph U}

theorem copies_mono_host (f : H ↪g K) : copies G H≤copies G K := by
  let e : (G ↪g H) ↪ (G ↪g K) := ⟨fun h => h.trans f,fun h j eq =>
    RelEmbedding.ext fun v => f.injective (congrArg (fun g : G ↪g K => g v) eq)⟩
  have bound : labelled G H≤labelled G K := Fintype.card_le_of_embedding e
  rw [labelled_eq,labelled_eq] at bound
  exact (Nat.mul_le_mul_right_iff (aut_pos G)).mp bound

theorem copies_iso_host (e : H ≃g K) : copies G H=copies G K :=
  le_antisymm (copies_mono_host G e.toRelEmbedding) (copies_mono_host G e.symm.toRelEmbedding)

private theorem vertex_bdd (n : ℕ) :
    BddAbove {k | ∃ H : SimpleGraph (Fin n), copies G H=k} := by
  refine ⟨n.choose (Fintype.card V),?_⟩
  rintro _ ⟨H,rfl⟩; simpa using copies_le_choose G H

theorem copies_le_vertexExtremum (H : SimpleGraph W) :
    copies G H≤vertexExtremum G (Fintype.card W) := by
  apply le_csSup (vertex_bdd G _) ⟨H.overFin rfl,(copies_iso_host G (H.overFinIso rfl)).symm⟩

theorem vertexExtremum_attained (n : ℕ) :
    ∃ H : SimpleGraph (Fin n), copies G H=vertexExtremum G n := by
  apply Nat.sSup_mem (s:={k | ∃ H : SimpleGraph (Fin n), copies G H=k}) _ (vertex_bdd G n)
  exact ⟨_,⊥,rfl⟩

omit [Fintype V] in
private theorem edge_bdd (noIsolates : ∀ v,∃ u,G.Adj v u) (m : ℕ) :
    BddAbove {k | ∃ n, ∃ H : SimpleGraph (Fin n), H.edgeFinset.card=m ∧ copies G H=k} := by
  refine ⟨2^(2*m),?_⟩
  rintro _ ⟨n,H,rfl,rfl⟩
  let ends := univ.image (fun d : H.Dart => d.fst)
  have sub : copySets G H⊆ends.powerset := by
    intro S h
    obtain ⟨e⟩ := (mem_copySets ..).mp h
    apply mem_powerset.mpr
    intro v hv
    obtain ⟨a,ha⟩ := e.surjective (⟨v,hv⟩ : S)
    obtain ⟨b,adj⟩ := noIsolates a
    let d : H.Dart := ⟨(e a,e b),e.map_rel_iff.mpr adj⟩
    exact mem_image.mpr ⟨d,mem_univ _,congrArg Subtype.val ha⟩
  have size : ends.card≤2*H.edgeFinset.card := by
    simpa only [card_univ,H.dart_card_eq_twice_card_edges] using card_image_le (s:=univ) (f:=fun d : H.Dart => d.fst)
  exact (card_le_card sub).trans ((card_powerset ends).le.trans (Nat.pow_le_pow_right (by decide) size))

theorem copies_le_edgeExtremum (H : SimpleGraph W) (noIsolates : ∀ v,∃ u,G.Adj v u) :
    copies G H≤edgeExtremum G H.edgeFinset.card := by
  apply le_csSup (edge_bdd G noIsolates _)
  exact ⟨_,H.overFin rfl,(H.overFinIso rfl).card_edgeFinset_eq.symm,(copies_iso_host G (H.overFinIso rfl)).symm⟩

/-- A matching with exactly m edges, including m = 0. -/
def matchingHost (m : ℕ) : SimpleGraph (Fin m × Bool) where
  Adj a b := a.1=b.1 ∧ a.2≠b.2
  symm.symm _ _ h := ⟨h.1.symm,h.2.symm⟩
  loopless.irrefl _ h := h.2 rfl

theorem matchingHost_edges (m : ℕ) : (matchingHost m).edgeFinset.card=m := by
  let e : (matchingHost m).Dart ≃ Fin m × Bool :=
    { toFun := fun d => d.fst
      invFun := fun a => ⟨(a,(a.1,!a.2)),rfl,by change a.2≠ !a.2; cases a.2 <;> decide⟩
      left_inv := by
        rintro ⟨⟨⟨i,b⟩,⟨j,c⟩⟩,h⟩
        change i=j ∧ b≠c at h
        obtain ⟨rfl,ne⟩ := h
        cases b <;> cases c <;> simp_all
      right_inv := fun _ => rfl }
  have h := Fintype.card_congr e
  rw [dart_card_eq_twice_card_edges] at h
  simp at h
  omega

omit [Fintype V] in
theorem edgeExtremum_attained (noIsolates : ∀ v,∃ u,G.Adj v u) (m : ℕ) :
    ∃ n, ∃ H : SimpleGraph (Fin n), H.edgeFinset.card=m ∧ copies G H=edgeExtremum G m := by
  apply Nat.sSup_mem _ (edge_bdd G noIsolates m)
  let M := matchingHost m
  exact ⟨_,_,M.overFin rfl,(M.overFinIso rfl).card_edgeFinset_eq.symm.trans (matchingHost_edges m),rfl⟩

end
end EdgeInducibility
