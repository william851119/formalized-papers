import NearlyEven.CompletionRun

namespace NearlyEven.Completion
open Finset EvenDegeneracy.Random
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V]

def Wires (A : Finset V) (mate : V→V) (z u v : V) : Prop :=
  ∃x∈A, (u=mate x ∧ (v=x ∨ v=z)) ∨ (v=mate x ∧ (u=x ∨ u=z))

/-- Leave all old edges outside the reserved set intact. Add precisely the
matching pairs and the edges from their helpers to the center. -/
def attach (old : SimpleGraph V) (A B : Finset V) (mate : V→V) (z : V) : SimpleGraph V where
  Adj u v := u≠v ∧ if u∈B ∨ v∈B then Wires A mate z u v else old.Adj u v
  symm := by
    constructor
    intro u v h
    refine ⟨h.1.symm,?_⟩
    by_cases mem : u∈B ∨ v∈B
    · obtain ⟨x,hx,wire⟩ := if_pos mem ▸ h.2
      rw [if_pos mem.symm]
      exact ⟨x,hx,wire.symm⟩
    · rw [if_neg (fun h=>mem h.symm)]
      exact (show old.Adj u v by simpa [mem] using h.2).symm
  loopless := ⟨fun _ h=>h.1 rfl⟩

theorem attach_old (old : SimpleGraph V) (A B : Finset V) (mate : V→V) (z : V) {u v : V}
    (hu : u∉B) (hv : v∉B) : (attach old A B mate z).Adj u v ↔ old.Adj u v := by
  change (u≠v ∧ ite _ _ _) ↔ _
  simpa only [hu,hv,or_false,if_false] using (and_iff_right_of_imp (fun h : old.Adj u v=>h.ne))

theorem exists_matching {A B : Finset V} (room : A.card<B.card) :
    ∃ z∈B, ∃mate : V→V, (∀x∈A,mate x∈B) ∧ Set.InjOn mate (A:Set V) ∧ ∀x∈A,mate x≠z := by
  obtain ⟨z,hz⟩ := card_pos.mp (Nat.zero_lt_of_lt room)
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α:=↥A) (β:=↥(B.erase z))
    (by simp [card_erase_of_mem hz]; omega)
  let mate (x : V) := if h : x∈A then (e ⟨x,h⟩).val else x
  have image (x : V) (h : x∈A) : mate x=(e ⟨x,h⟩).val := dif_pos h
  refine ⟨z,hz,mate,fun x h=>image x h ▸ mem_of_mem_erase (e ⟨x,h⟩).prop,?_,?_⟩
  · intro x hx y hy eq
    rw [image x hx,image y hy] at eq
    exact congrArg Subtype.val (e.injective (Subtype.ext eq))
  · intro x hx
    rw [image x hx]
    exact (mem_erase.mp (e ⟨x,hx⟩).prop).1

theorem attach_gadget (old : SimpleGraph V) {A B : Finset V} (dis : Disjoint A B) {z : V} (hz : z∈B)
    {mate : V→V} (matched : ∀x∈A,mate x∈B) (inj : Set.InjOn mate (A:Set V))
    (nz : ∀x∈A,mate x≠z) : Gadget (attach old A B mate z) A B mate z := by
  have out {x} (xa : x∈A) : mate x∉A := fun h=>disjoint_left.mp dis h (matched x xa)
  refine ⟨dis,hz,matched,inj,nz,?_,?_⟩
  · intro x xa w _
    change (mate x≠w ∧ ite _ _ _) ↔ _
    rw [if_pos (Or.inl (matched x xa))]
    constructor
    · rintro ⟨_,a,ha,⟨eq,h⟩|⟨_,h|h⟩⟩
      · simpa [inj xa ha eq] using h
      · exact False.elim (out xa (h ▸ ha))
      · exact False.elim (nz x xa h)
    · intro h
      refine ⟨?_,x,xa,Or.inl ⟨rfl,h⟩⟩
      rcases h with rfl|rfl
      · intro eq; apply out xa; rwa [eq]
      · exact nz x xa
  · intro w wb wy wz u _ h
    have wire : Wires A mate z w u := by simpa [attach,wb] using h.2
    obtain ⟨a,ha,⟨eq,_⟩|⟨_,eq|eq⟩⟩ := wire
    · exact wy (eq ▸ mem_image_of_mem mate ha)
    · exact disjoint_left.mp dis (eq ▸ ha) wb
    · exact wz eq

theorem attach_external {old : SimpleGraph V} {A B : Finset V} {mate : V→V} {z w x : V}
    (hz : z∈B) (matched : ∀a∈A,mate a∈B) (wb : w∈B) (xa : x∉A) (xb : x∉B) :
    ¬(attach old A B mate z).Adj w x := by
  intro h
  have wire : Wires A mate z w x := by simpa [attach,wb] using h.2
  obtain ⟨a,ha,⟨_,eq|eq⟩|⟨eq,_⟩⟩ := wire
  · exact xa (eq ▸ ha)
  · exact xb (eq ▸ hz)
  · exact xb (eq ▸ matched a ha)

theorem Gadget.labels_left {G : SimpleGraph V} {A B : Finset V} {mate : V→V} {z : V}
    (D : Gadget G A B mate z) (R : Finset V) :
    ∀x∈A,labelAfter G (fun _=>0) (A\R) (mate x)=if x∈R then 0 else 1 := by
  intro x xa
  have term (v) (hv : v∈A\R) : edgeBit G (mate x) v=if v=x then 1 else 0 := by
    have va := (mem_sdiff.mp hv).1
    have vz : v≠z := fun e=>D.center_out (e ▸ va)
    simp [edgeBit,D.leaf x xa v (mem_union_left _ va),vz]
  simp only [labelAfter,zero_add,sum_congr rfl term,sum_ite_eq',mem_sdiff,xa,true_and]
  by_cases h : x∈R <;> simp [h]

theorem Gadget.labels_isolated {G : SimpleGraph V} {A B : Finset V} {mate : V→V} {z : V}
    (D : Gadget G A B mate z) (R : Finset V) {w : V} (wb : w∈B) (wy : w∉A.image mate) (wz : w≠z) :
    labelAfter G (fun _=>0) (A\R) w=0 := by
  unfold labelAfter
  rw [zero_add]
  exact sum_eq_zero (fun x hx=>by simp [edgeBit,D.isolated w wb wy wz x (mem_union_left _ (mem_sdiff.mp hx).1)])

end
end NearlyEven.Completion
