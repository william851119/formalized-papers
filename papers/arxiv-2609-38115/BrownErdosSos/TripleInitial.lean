import BrownErdosSos.TripleSeed

namespace BrownErdosSos.Triple
open Finset
noncomputable section
variable {V : Type*} [Fintype V]

open scoped Classical in
structure Properties (S : Seed V 3 2) (core : Finset V) (level : ℕ) : Prop where
  count : 3*S.E.card=S.J.card+3
  core_mem : core∈S.E
  sparse : ∀B⊆S.E,B.Nonempty→B.card+2≤(vertices B).card
  parity : ∀B⊆S.E,Tight B 1 2→2<B.card→core∈B ∧ Odd B.card
  delay : ∀B⊆S.E,Tight B 1 2→∀p⊆vertices B,p.card=2→p∉S.J→2*level+1≤B.card

/-- The first three labels are a,b,c. The following labels are the three private pairs. -/
def core0 : Finset (Fin 9) := {0,1,2}
def edges0 : Graph (Fin 9) := {core0,{0,3,4},{1,3,4},{1,5,6},{2,5,6},{2,7,8},{0,7,8}}
def points0 (B : Graph (Fin 9)) := B.biUnion id
def pairs0 := edges0.biUnion fun e=>e.powersetCard 2

private theorem points0_eq (B : Graph (Fin 9)) : points0 B=vertices B := by
  ext x
  simp [points0,vertices]
private theorem pairs0_eq : pairs0=shadow edges0 2 := by
  ext p
  simp [pairs0,shadow]

attribute [local instance 2100] Finset.decidableDforallFinset
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

def initial : Seed (Fin 9) 3 2 where
  E := edges0
  J := pairs0
  nonemptyE := ⟨core0,by decide⟩
  spanning := by rw [←points0_eq]; decide
  uniformE := by unfold Uniform; decide
  uniformJ := by unfold Uniform; decide
  reserved := subset_of_eq pairs0_eq.symm

private theorem certificate :
    ∀ B∈edges0.powerset,B≠∅ →
      B.card+2≤(points0 B).card ∧
      ((points0 B).card≤B.card+2 →
        (2<B.card→core0∈B ∧ B.card%2=1) ∧
        (B.card<3→(points0 B).powersetCard 2⊆pairs0)) := by
  letI : Decidable (∀ B∈edges0.powerset,B≠∅ →
      B.card+2≤(points0 B).card ∧ ((points0 B).card≤B.card+2 →
        (2<B.card→core0∈B ∧ B.card%2=1) ∧
        (B.card<3→(points0 B).powersetCard 2⊆pairs0))) := @Finset.decidableDforallFinset _ _ _ (fun _ _=>inferInstance)
  decide

theorem initial_properties : Properties initial core0 1 where
  count := by change 3*edges0.card=pairs0.card+3; decide
  core_mem := by decide
  sparse B sub ne := by
    rw [←points0_eq]
    exact (certificate B (mem_powerset.mpr sub) ne.ne_empty).1
  parity B sub tight three := by
    obtain ⟨ne,small⟩ := tight
    have h := (certificate B (mem_powerset.mpr sub) ne.ne_empty).2
      (by simpa [points0_eq] using small)
    exact ⟨(h.1 three).1,Nat.odd_iff.mpr (h.1 three).2⟩
  delay B sub tight p pv pc out := by
    obtain ⟨ne,small⟩ := tight
    have h := (certificate B (mem_powerset.mpr sub) ne.ne_empty).2
      (by simpa [points0_eq] using small)
    by_contra! bad
    exact out (h.2 bad (mem_powersetCard.mpr ⟨by rwa [points0_eq],pc⟩))

end
end BrownErdosSos.Triple
