import BrownErdosSos.Conflicts

namespace BrownErdosSos.Alteration
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] {N q r t : ℕ}

abbrev Arity (a : ℕ) := ↥(Icc 2 a)
abbrev ConflictIndex (B : Graph V) (a N : ℕ) :=
  (h : Arity a) × ((Fin h.val→Transversal V N) × ConflictCode B h.val)

/-- Each ordered tuple is counted together with its recorded conflict decoration. -/
def conflicts (S : Seed V r t) (a b : ℕ) (M : Finset (Transversal V N)) :
    Finset (ConflictIndex (dangerous S b) a N) :=
  univ.filter fun c=>Recorded S a b c.2.1 c.2.2 ∧ ∀i,c.2.1 i∈M

def ConflictFree (S : Seed V r t) (a b : ℕ) (M : Finset (Transversal V N)) :=
  ∀q,2≤q → q≤a → ∀F : Fin q→Transversal V N,(∀i,F i∈M) →
    ∀c : ConflictCode (dangerous S b) q,¬Recorded S a b F c

def firstMap {B : Graph V} {a : ℕ} (k : ConflictIndex B a N) : Transversal V N :=
  k.2.1 ⟨0,by have h := (mem_Icc.mp k.1.prop).1; omega⟩

/-- Delete one participating map per recorded conflict, allowing multiple
conflicts to choose the same map. The predicates on a fixed tuple are independent
of the other maps still present. -/
theorem delete_conflicts (S : Seed V r t) (a b : ℕ) (A : Finset (Transversal V N)) :
    ∃M⊆A, A.card≤M.card+(conflicts S a b A).card ∧ ConflictFree S a b M := by
  let bad := conflicts S a b A
  let removed := bad.image firstMap
  let M := A\removed
  have sub : M⊆A := sdiff_subset
  have cost : A.card≤M.card+bad.card :=
    calc A.card ≤ M.card+removed.card := by
           have cap := card_le_card (show A⊆M∪removed from fun f hf=>by
             by_cases gone : f∈removed
             · exact mem_union_right _ gone
             · exact mem_union_left _ (mem_sdiff.mpr ⟨hf,gone⟩))
           exact cap.trans (card_union_le ..)
         _ ≤ _ := Nat.add_le_add_left card_image_le _
  refine ⟨M,sub,cost,?_⟩
  intro q lo hi F kept code rec
  let c : ConflictIndex (dangerous S b) a N := ⟨⟨q,mem_Icc.mpr ⟨lo,hi⟩⟩,F,code⟩
  have present : c∈bad := mem_filter.mpr ⟨mem_univ _,rec,fun i=>sub (kept i)⟩
  have gone : firstMap c∈removed := mem_image.mpr ⟨c,present,rfl⟩
  exact (mem_sdiff.mp (kept ⟨0,by omega⟩)).2 gone

theorem survivors_collision_free (S : Seed V r t) {a b : ℕ} (width : 2≤a)
    (M : Finset (Transversal V N)) (free : ConflictFree S a b M) {f g : M} (ne : f≠g) :
    (copyPoints f.val∩copyPoints g.val).card≤t := by
  let F : Fin 2→Transversal V N := fun i=>if i=0 then f.val else g.val
  have neq : f.val≠g.val := fun h=>ne (Subtype.ext h)
  have inj : Function.Injective F := by
    intro i j eq
    fin_cases i <;> fin_cases j
    · rfl
    · exact (neq eq).elim
    · exact (neq eq.symm).elim
    · rfl
  have kept (i : Fin 2) : F i∈M := by unfold F; split <;> first | exact f.prop | exact g.prop
  by_contra! overlap
  apply free 2 le_rfl width F kept (.inl ()) ⟨inj,rfl,?_⟩
  intro clear
  exact overlap.not_ge (clear 0 1 (by decide))

end
end BrownErdosSos.Alteration
