import BrownErdosSos.CyclicOverlap
import BrownErdosSos.ExactConflict
import Mathlib.Tactic.FinCases

namespace BrownErdosSos.Alteration
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] {N q r t a b : ℕ}

theorem pair_overlap (F : Fin 2→Transversal V N) :
    vertexOverlap F=(copyPoints (F 0)∩copyPoints (F 1)).card := by
  have union : imageVertices F=copyPoints (F 0)∪copyPoints (F 1) := by
    ext v
    simp only [imageVertices,copyPoints,mem_biUnion,mem_univ,true_and,mem_union]
    constructor
    · rintro ⟨i,hi⟩; fin_cases i <;> simp_all
    · rintro (h|h); exact ⟨0,h⟩; exact ⟨1,h⟩
  have cnt := card_union_add_card_inter (copyPoints (F 0)) (copyPoints (F 1))
  have sz (i : Fin 2) : (copyPoints (F i)).card=Fintype.card V := by simp [copyPoints]
  rw [sz,sz] at cnt
  rw [vertexOverlap,union]
  omega

theorem collision_overlap (F : Fin 2→Transversal V N) (bad : ¬CollisionFree F t) :
    t+1≤vertexOverlap F := by
  rw [pair_overlap]
  unfold CollisionFree at bad
  push Not at bad
  obtain ⟨i,j,ne,many⟩ := bad
  fin_cases i <;> fin_cases j <;> simp_all [inter_comm]

def IsExact {B : Graph V} (c : ConflictCode B q) : Prop := match c with
  | .inr (.inr (.inr _)) => True
  | _ => False

variable {S : Seed V r t} {F : Fin q→Transversal V N} {c : ConflictCode (dangerous S b) q}

theorem Recorded.arity (h : Recorded S a b F c) (tr : t<r) (a2 : 2≤a) : 2≤q ∧ q≤a := by
  rcases c with u | (cy | (D | D))
  · have eq := h.2.1
    omega
  · exact ⟨h.2.1,h.2.2.1⟩
  · exact ⟨h.2.1,h.2.2.1.arity tr⟩
  · exact ⟨h.2.1,h.2.2.1.arity tr⟩

/-- Fact 3.16 for the first three types of conflict. -/
theorem fact3_16 (tr : t<r) (ht : 0<t) (friendly : Friendly S a b) (h : Recorded S a b F c)
    (easy : ¬IsExact c) : t*q-t+1≤vertexOverlap F := by
  rcases c with u | (cy | (D | D))
  · have eq := h.2.1
    subst q
    have surplus := collision_overlap F h.2.2
    omega
  · exact cycle_overlap (fun p hp=>((mem_dangerous S b p).mp hp).1) F h.2.1 h.2.2.2
  · exact supercritical_overlap h.2.2.1 tr ht h.2.1 friendly h.2.2.2
  · exact False.elim (easy trivial)

/-- The deterministic overlap alternatives used in the first-moment estimate.
All four recorded sorts use the same finite decoration type at each arity. -/
theorem recorded_dichotomy (tr : t<r) (ht : 0<t) (friendly : Friendly S a b)
    (odd : Odd b) (width : b+2≤a) (h : Recorded S a b F c) :
    t*q-t+1≤vertexOverlap F ∨ (IsExact c ∧ vertexOverlap F=t*q-t ∧
      dangerousOverlap (dangerous S b) F≤q-2) := by
  by_cases exactC : IsExact c
  · rcases c with u | (cy | (D | D)) <;> try contradiction
    obtain ⟨_,two,ok,forest,eq,bad⟩ := h
    exact (exact_dichotomy ok tr friendly odd width two forest eq bad).imp_right (And.intro exactC)
  · exact Or.inl (fact3_16 tr ht friendly h exactC)

end
end BrownErdosSos.Alteration
