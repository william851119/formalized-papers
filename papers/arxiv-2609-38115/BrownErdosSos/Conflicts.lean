import BrownErdosSos.Transversal
import BrownErdosSos.IncidenceCount

namespace BrownErdosSos.Alteration
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] {N q r t : ℕ}

def copyPoints (f : Transversal V N) := (univ : Finset V).map (embed f)

def CollisionFree (F : Fin q→Transversal V N) (t : ℕ) : Prop :=
  ∀ i j, i≠j → (copyPoints (F i) ∩ copyPoints (F j)).card≤t

def junctionGraph (B : Graph V) (F : Fin q→Transversal V N) :=
  incidenceGraph (fun (x : junctions B F) (i : Fin q)=>i∈junctionScope F x.val)

abbrev CycleCode (B : Graph V) (q : ℕ) := (Fin q→Fin q) × (Fin q→↥B)

def nextIndex (i : Fin q) : Fin q :=
  ⟨(i.val+1)%q,Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

def cycleMark {B : Graph V} (F : Fin q→Transversal V N) (c : CycleCode B q)
    (i : Fin q) : Mark B N := ⟨c.2 i,restriction (c.2 i).val (F (c.1 i))⟩

/-- In cyclic order, the mark reconstructed at a row must also be carried
by the next row. Distinct full labels count separately even for identical scopes. -/
def CycleFits {B : Graph V} (F : Fin q→Transversal V N) (c : CycleCode B q) : Prop :=
  Function.Injective c.1 ∧ Function.Injective (cycleMark F c) ∧
    ∀i, c.1 (nextIndex i)∈junctionScope F (cycleMark F c i)

def unionParts (F : Fin q→Transversal V N) (D : Fin q→Graph V) :=
  univ.biUnion fun i=>Packing.relabel (embed (F i)) (D i)

def ValidParts (S : Seed V r t) (F : Fin q→Transversal V N) (D : Fin q→Graph V) (a : ℕ) : Prop :=
  CollisionFree F t ∧ (∀i, D i⊆S.E ∧ (D i).Nonempty) ∧ (unionParts F D).card≤a

/-- The four sorts of decorations in Definition 3.12. Their finite index
type is independent of the size of the blow-up. -/
abbrev ConflictCode (B : Graph V) (q : ℕ) :=
  Unit ⊕ (CycleCode B q ⊕ ((Fin q→Graph V) ⊕ (Fin q→Graph V)))

def Recorded (S : Seed V r t) (a b : ℕ) (F : Fin q→Transversal V N)
    (c : ConflictCode (dangerous S b) q) : Prop :=
  Function.Injective F ∧ match c with
    | .inl _ => q=2 ∧ ¬CollisionFree F t
    | .inr (.inl cycle) => 2≤q ∧ q≤a ∧ CycleFits F cycle
    | .inr (.inr (.inl D)) => 2≤q ∧ ValidParts S F D a ∧
        (vertices (unionParts F D)).card≤(r-t)*(unionParts F D).card+t-1
    | .inr (.inr (.inr D)) => 2≤q ∧ ValidParts S F D a ∧
        (junctionGraph (dangerous S b) F).IsAcyclic ∧
        (vertices (unionParts F D)).card=(r-t)*(unionParts F D).card+t ∧
        ((unionParts F D).card≤b+2 ∨ Odd (unionParts F D).card)

omit [Fintype V] in
theorem nextIndex_eq [NeZero q] (i : Fin q) : nextIndex i=i+1 := by
  apply Fin.ext
  simp only [nextIndex,Fin.val_add,Fin.val_one']
  exact (Nat.add_mod_mod ..).symm

omit [Fintype V] in
theorem forest_of_no_subcycle (B : Graph V) (F : Fin q→Transversal V N)
    (none : ∀ z, 2≤z → z≤q → ∀ e : Fin z ↪ Fin q, ∀ c : CycleCode B z,
      ¬CycleFits (F ∘ e) c) : (junctionGraph B F).IsAcyclic := by
  by_contra bad
  obtain ⟨z,hz,ring⟩ := exists_incidenceCycle_of_not_acyclic bad
  letI : NeZero z := ⟨by omega⟩
  obtain ⟨R⟩ := ring
  let c : CycleCode B z := (id,fun i=>(R.row i).val.1)
  have mark (i : Fin z) : cycleMark (F ∘ R.mark) c i=(R.row i).val := by
    have inc := (mem_filter.mp (R.incoming i)).2
    exact Sigma.ext rfl (heq_of_eq inc)
  have contained : z≤q := by simpa using Fintype.card_le_of_injective _ R.mark.injective
  apply none z hz contained R.mark c
  refine ⟨Function.injective_id,fun i j eq=>R.row.injective (Subtype.ext (by simpa only [mark] using eq)),?_⟩
  intro i
  rw [mark,nextIndex_eq]
  exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp (R.outgoing i)).2⟩

theorem forest_of_no_recorded_cycle (S : Seed V r t) {a b : ℕ} (F : Fin q→Transversal V N)
    (inj : Function.Injective F) (small : q≤a)
    (none : ∀ z, 2≤z → z≤q → ∀ e : Fin z ↪ Fin q, ∀ c : CycleCode (dangerous S b) z,
      ¬Recorded S a b (F ∘ e) (.inr (.inl c))) : (junctionGraph (dangerous S b) F).IsAcyclic := by
  apply forest_of_no_subcycle
  intro z hz zq e c fit
  exact none z hz zq e c ⟨inj.comp e.injective,hz,zq.trans small,fit⟩

end
end BrownErdosSos.Alteration
