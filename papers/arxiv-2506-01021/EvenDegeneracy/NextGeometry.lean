import EvenDegeneracy.UWAtom
import EvenDegeneracy.QueryLaw

namespace EvenDegeneracy.UW.Prefix
open Finset Random CliquePowers.Entropy
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [LinearOrder V] {s : ℕ} (F : Prefix V s)

def raw (extra : Bool) (A : Finset V) := potentialWithin A ∪ (F.grid extra).sigma₁ F.left
def outsideMask (extra : Bool) := (univ : Finset (Pair V)) \ (F.grid extra).sigma

theorem raw_outside (extra : Bool) (A : Finset V) (disj : Disjoint A F.W) :
    F.raw extra A ⊆ F.outsideMask extra := by
  intro e he
  apply mem_sdiff.mpr
  refine ⟨mem_univ _,?_⟩
  rcases mem_union.mp he with h|h
  · obtain ⟨u,hu,v,hv,eq⟩ := (mem_between ..).mp h
    have uW := disjoint_left.mp disj hu
    have vW := disjoint_left.mp disj hv
    have ur : u∉F.reserve := fun h => uW (F.reserve_sub h)
    have vr : v∉F.reserve := fun h => vW (F.reserve_sub h)
    rw [(F.grid extra).pair_sigma e eq]
    change ¬((u∈F.W ∧ v∈F.W) ∨ (u∉F.W ∧ v∈F.reserve) ∨ (v∉F.W ∧ u∈F.reserve))
    tauto
  · exact fun hs => (mem_sdiff.mp h).2 (mem_union_right _ hs)

abbrev current := F.candidateBlock F.order.length

def visitKey (w : F.current) : (F.grid true).Key :=
  let i : Fin (F.order.length+true.toNat) := ⟨F.order.length,by simp⟩
  ⟨(i,w.val),(F.candidate_index true i w.val).mp w.property⟩

def visitRows (P : Finset V) : F.current ↪ (F.grid true).Index P where
  toFun w := some (.inr (F.visitKey w))
  inj' := by
    intro a b h
    have eq := Sum.inr.inj (Option.some.inj h)
    exact Subtype.ext (congrArg (fun (k : (F.grid true).Key) => k.val.2) eq)

theorem current_live (w : F.current) : w.val∈F.left := by
  have h : w.val∈F.candidateBlock F.order.length := w.property
  rw [F.current_candidates] at h
  exact (mem_inter.mp h).2

theorem current_in (w : F.current) : w.val∈F.W := (F.visitKey w).property.1

theorem current_off_reserve (w : F.current) : w.val∉F.reserve :=
  (F.grid true).center_not_reserve (F.visitKey w)

def testEdges (u : V) (off : u∉F.W) : F.current ↪ Pair V where
  toFun w := pair u w.val (fun h => off (h.symm ▸ F.current_in w))
  inj' := by
    intro a b h
    have eq := Sym2.eq_iff.mp (congrArg Subtype.val h)
    exact Subtype.ext (eq.elim And.right (fun t => t.2.trans t.1))

theorem test_available (u : V) (off : u∉F.W) (w : F.current) :
    F.testEdges u off w∈F.outsideMask true := by
  apply mem_sdiff.mpr
  refine ⟨mem_univ _,?_⟩
  rw [(F.grid true).pair_sigma _ (show (F.testEdges u off w).val=Sym2.mk u w.val from rfl)]
  change ¬((u∈F.W ∧ w.val∈F.W) ∨ (u∉F.W ∧ w.val∈F.reserve) ∨ (w.val∉F.W ∧ u∈F.reserve))
  have := F.current_in w
  have := F.current_off_reserve w
  tauto

theorem test_unseen (A : Finset V) (disj : Disjoint A F.W) (u : V) (off : u∉F.W) (alive : u∈F.left)
    (w : F.current) : F.testEdges u off w∉F.raw true A := by
  intro h
  let e := F.testEdges u off w
  have eq : e.val=Sym2.mk u w.val := rfl
  rcases mem_union.mp h with h|h
  · have nw := disjoint_right.mp disj (F.current_in w)
    rcases (pair_between_iff e eq A A).mp h with t|t
    · exact nw t.2
    · exact nw t.1
  · exact (mem_sdiff.mp h).2 (mem_union_left _ ((pair_between_iff e eq F.left F.left).mpr
      (Or.inl ⟨alive,F.current_live w⟩)))

theorem row_current (A P : Finset V) (x : Pair V → Bit) (w : F.current) :
    rowBits (F.fullRows true A P) x (F.visitRows P w) = ∑ e∈star w.val F.left,x e := by
  change (∑ e∈star w.val (F.liveRow F.order.length),x e)=_
  simp [liveRow]

end
end EvenDegeneracy.UW.Prefix
