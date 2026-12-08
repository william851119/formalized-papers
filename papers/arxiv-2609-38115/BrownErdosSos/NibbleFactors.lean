import BrownErdosSos.NibbleIndependence

namespace BrownErdosSos.Nibble
open Finset
open scoped Classical
noncomputable section
variable {X I : Type*}

/-- Each resource forbids two incident candidates. Each conflict forbids selecting
its entire scope. Separate factor labels keep the bipartite incidence graph explicit. -/
structure Factors (X I : Type*) where
  edges : Finset X
  factors : Finset I
  resource : I→Bool
  scope : I→Finset X

def Factors.legal (H : Factors X I) (A : Finset X) := A⊆H.edges ∧ ∀i∈H.factors,
  if H.resource i then (A∩H.scope i).card≤1 else ¬H.scope i⊆A

def Factors.ready (H : Factors X I) (i : I) (e : X) (U : Finset X) : Prop :=
  if H.resource i then Disjoint ((H.scope i).erase e) U else ¬(H.scope i).erase e⊆U
def Factors.protect (H : Factors X I) (e : X) (U : Finset X) :=
  ∀i∈H.factors,e∈H.scope i → H.ready i e U

/-- A newly accepted candidate must survive its proposal, its independent damping
coin, and all resource and conflict checks against the past and current proposals. -/
def Factors.step (H : Factors X I) (A B C : Finset X) :=
  A ∪ (((B∩C)∩H.edges).filter fun e=>e∉A ∧ H.protect e (A∪B))

def Factors.run (H : Factors X I) (B C : ℕ→Finset X) : ℕ→Finset X
  | 0 => ∅
  | q+1 => H.step (H.run B C q) (B q) (C q)

theorem Factors.mem_step (H : Factors X I) (A B C : Finset X) (e : X) :
    e∈H.step A B C ↔ e∈A ∨ (e∈B ∧ e∈C ∧ e∈H.edges ∧ e∉A ∧ H.protect e (A∪B)) := by
  simp [step,and_assoc]

theorem Factors.step_legal (H : Factors X I) (A B C : Finset X) (ok : H.legal A) : H.legal (H.step A B C) := by
  have new (e : X) (mem : e∈H.step A B C) (old : e∉A) := ((H.mem_step ..).mp mem).resolve_left old
  have contained : H.step A B C⊆A∪B := by
    intro e he
    exact ((H.mem_step ..).mp he).elim (mem_union_left _) (fun h=>mem_union_right _ h.1)
  constructor
  · intro e he; exact ((H.mem_step ..).mp he).elim (fun h=>ok.1 h) (fun h=>h.2.2.1)
  intro i hi
  have prior := ok.2 i hi
  by_cases ext : H.step A B C∩H.scope i⊆A
  · cases res : H.resource i
    · simp only [res,Bool.false_eq_true,if_false] at prior ⊢
      intro all
      exact prior (fun x hx=>ext (mem_inter.mpr ⟨all hx,hx⟩))
    · simp only [res,if_true] at prior ⊢
      exact (card_le_card (subset_inter ext inter_subset_right)).trans prior
  · obtain ⟨e,he,no⟩ := Finset.not_subset.mp ext
    obtain ⟨sel,hit⟩ := mem_inter.mp he
    have ready := (new e sel no).2.2.2.2 i hi hit
    cases res : H.resource i
    · simp only [Factors.ready,res,Bool.false_eq_true,if_false] at ready ⊢
      intro all
      exact ready ((erase_subset ..).trans (all.trans contained))
    · simp only [Factors.ready,res,if_true] at ready ⊢
      apply (card_le_card (t:=({e} : Finset X)) ?_).trans (card_singleton e).le
      intro x hx
      by_contra! bad
      have ne := fun h : x=e=>bad (mem_singleton.mpr h)
      exact Finset.disjoint_left.mp ready (mem_erase.mpr ⟨ne,(mem_inter.mp hx).2⟩) (contained (mem_inter.mp hx).1)

theorem Factors.run_legal (H : Factors X I) (nonempty : ∀i∈H.factors,H.resource i=false → (H.scope i).Nonempty)
    (B C : ℕ→Finset X) (q : ℕ) : H.legal (H.run B C q) := by
  induction q with
  | zero =>
    refine ⟨empty_subset _,fun i h=>?_⟩
    cases res : H.resource i
    · simpa only [run,Bool.false_eq_true,if_false,subset_empty] using (nonempty _ h res).ne_empty
    · simp [run]
  | succ q ih => exact H.step_legal _ _ _ ih

theorem Factors.proposal_needed (H : Factors X I) (B C : ℕ→Finset X) (q : ℕ) (e : X)
    (hit : e∈H.run B C q) : ∃s<q,e∈B s := by
  induction q with
  | zero => simp [run] at hit
  | succ q ih =>
    rcases (H.mem_step ..).mp hit with old|n
    · obtain ⟨s,hs,h⟩ := ih old
      exact ⟨s,by omega,h⟩
    · exact ⟨q,by omega,n.1⟩

def Factors.incident (H : Factors X I) (e : X) := H.factors.filter (fun i=>e∈H.scope i)
def Factors.halo (H : Factors X I) (U : Finset X) := U∪
  (H.factors.filter (fun i=>¬Disjoint U (H.scope i))).biUnion H.scope
def Factors.ball (H : Factors X I) : ℕ→Finset X→Finset X
  | 0,U=>U
  | q+1,U=>H.ball q (H.halo U)

theorem Factors.self_halo (H : Factors X I) (U : Finset X) : U⊆H.halo U := subset_union_left
theorem Factors.scope_halo (H : Factors X I) {U : Finset X} {e : X} (he : e∈U) {i : I} (hi : i∈H.factors)
    (hit : e∈H.scope i) : H.scope i⊆H.halo U := by
  intro x hx
  apply mem_union_right _
  exact mem_biUnion.mpr ⟨i,mem_filter.mpr ⟨hi,fun d=>Finset.disjoint_left.mp d he hit⟩,hx⟩

theorem Factors.self_ball (H : Factors X I) (q : ℕ) (U : Finset X) : U⊆H.ball q U := by
  induction q generalizing U with
  | zero => exact Subset.rfl
  | succ q ih => exact (H.self_halo U).trans (ih _)

end
end BrownErdosSos.Nibble
