import EdgeInducibility.LocalSubstitution
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

namespace EdgeInducibility.LocalGraph
noncomputable section
variable {V W : Type*}

/-- The unchanged vertices are the left summand, and the replacement for the
distinguished vertex is the right summand. -/
def substitutionPart : V ⊕ W → Option V := Sum.elim some (fun _=>none)

def insertGraph (H : LocalGraph W) : LocalGraph (V ⊕ W) where
  mult x y := match x.1,y.1 with
    | .inr u,.inr v => H.mult (u,x.2) (v,y.2)
    | _,_=>0
  symm x y := by rcases x with ⟨x,i⟩; rcases y with ⟨y,j⟩; cases x <;> cases y <;> first | rfl | exact H.symm _ _
  loopless v i j := by cases v <;> first | rfl | exact H.loopless _ _ _

def replaceOne (G : LocalGraph (Option V)) (H : LocalGraph W) : LocalGraph (V ⊕ W) :=
  substitute G (insertGraph H) substitutionPart (fun _=>Equiv.refl _)

/-- Lemma 4.10 in its universal reading, with the signs on both graphs fixed. -/
def PrintedLemma4_10 : Prop := ∀ (V W : Type) [Fintype V] [Fintype W]
    (G : LocalGraph (Option V)) (H : LocalGraph W), G.Acyclic → H.Acyclic → (replaceOne G H).Acyclic

namespace SubstitutionBoundary
private def outer : LocalGraph (Option Unit) where
  mult x y := if (x.1=none ∧ x.2=true ∧ y.1≠none) ∨ (y.1=none ∧ y.2=true ∧ x.1≠none) then 1 else 0
  symm x y := by simp only [or_comm]
  loopless v i j := by cases v <;> simp

private def inner : LocalGraph Bool where
  mult x y := if x.1≠y.1 ∧ x.2=false ∧ y.2=false then 1 else 0
  symm x y := by simp only [ne_comm (a:=x.1) (b:=y.1),and_comm (a:=x.2=false) (b:=y.2=false)]
  loopless _ _ _ := by simp

private theorem outer_acyclic : outer.Acyclic := by
  let rank : Option Unit ↪ ℕ := ⟨fun v=>if v=none then 0 else 1,by
    intro x y h
    cases x <;> cases y <;> simp_all⟩
  apply TopologicalOrder.acyclic (G:=outer) ⟨rank,fun _=>true,?_⟩
  intro x y i j lt e
  cases x <;> cases y <;> simp_all [outer,rank]
  split at e <;> simp_all

private theorem inner_acyclic : inner.Acyclic := by
  let rank : Bool ↪ ℕ := ⟨Bool.toNat,by intro x y h; cases x <;> cases y <;> simp_all⟩
  apply TopologicalOrder.acyclic (G:=inner) ⟨rank,fun _=>false,?_⟩
  intro x y i j _ e
  change 0<(if _ then 1 else 0 : ℕ) at e
  split at e <;> simp_all

/-- The two copied vertices and the old neighbor form a locally directed triangle. -/
private theorem replaced_cycle : (replaceOne outer inner).AlternatingClosed := by
  let v : Fin 3→Unit ⊕ Bool := ![Sum.inr false,Sum.inl (),Sum.inr true]
  let o : Fin 3→Bool := ![true,true,false]
  let a : Fin 3→Bool := ![false,true,false]
  refine ⟨2,v,o,a,?_,?_⟩ <;> intro i <;> fin_cases i <;>
    simp [v,o,a,replaceOne,substitute,substitutionPart,insertGraph,outer,inner]

theorem not_printedLemma4_10 : ¬PrintedLemma4_10 := by
  intro universal
  exact universal Unit Bool outer inner outer_acyclic inner_acyclic replaced_cycle
end SubstitutionBoundary
end
end EdgeInducibility.LocalGraph
