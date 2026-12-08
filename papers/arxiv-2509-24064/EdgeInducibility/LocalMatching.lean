import EdgeInducibility.LocalGraph
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

namespace EdgeInducibility
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {X V : Type*}

/-- A fractional matching extended by zero to all ordered vertex pairs. -/
structure FractionalMatching [Fintype X] (G : SimpleGraph X) (w : X→X→ℝ) : Prop where
  symm : ∀x y,w x y=w y x
  nonneg : ∀x y,0≤w x y
  supported : ∀x y,¬G.Adj x y→w x y=0
  degree : ∀x,∑y,w x y≤1

def FractionalPerfect [Fintype X] (G : SimpleGraph X) (w : X→X→ℝ) : Prop :=
  FractionalMatching G w ∧ ∀ x, ∑y,w x y=1

namespace LocalGraph

variable (G : LocalGraph V)

def mate (x : V×Bool) : V×Bool := (x.1,!x.2)

@[simp] theorem mate_mate (x : V×Bool) : mate (mate x)=x := by
  rcases x with ⟨v,b⟩
  cases b <;> rfl

@[simp] theorem mate_ne (x : V×Bool) : mate x≠x := by
  rcases x with ⟨v,b⟩
  cases b <;> simp [mate]

theorem mate_eq_iff (x y : V×Bool) : y=mate x ↔ x.1=y.1 ∧ x.2≠y.2 := by
  rcases x with ⟨u,i⟩
  rcases y with ⟨v,j⟩
  cases i <;> cases j <;> simp [mate,eq_comm]

/-- Graphification augmented by the matching of opposite signs at each original vertex. -/
def matched : SimpleGraph (V×Bool) where
  Adj x y := (x.1=y.1 ∧ x.2≠y.2) ∨ 0<G.mult x y
  symm := ⟨fun x y h=>h.elim (fun ⟨eq,ne⟩=>Or.inl ⟨eq.symm,ne.symm⟩)
    (fun pos=>Or.inr (by rwa [G.symm]))⟩
  loopless := ⟨fun x=>by rcases x with ⟨v,i⟩; simp [G.loopless]⟩

def SignedSimple : Prop := ∀ x y,G.mult x y≤1

/-- Indicator weights of the vertical perfect matching. -/
def verticalWeight (x y : V×Bool) : ℝ := if y=mate x then 1 else 0

def VerticalUnique [Fintype V] : Prop := ∀ w, FractionalPerfect G.matched w → w=verticalWeight

theorem vertical_perfect [Fintype V] : FractionalPerfect G.matched verticalWeight := by
  have total (x : V×Bool) : ∑y,verticalWeight x y=1 := by simp [verticalWeight]
  refine ⟨⟨?_,?_,?_,fun x=>(total x).le⟩,total⟩
  · intro x y
    have iff : y=mate x ↔ x=mate y := by
      constructor <;> rintro rfl <;> simp
    simp only [verticalWeight,iff]
  · intro x y
    simp only [verticalWeight]
    split <;> simp
  · intro x y absent
    have ne : y≠mate x := fun eq=>absent (Or.inl ((mate_eq_iff _ _).mp eq))
    simp [verticalWeight,ne]

/-- Definition 4.3 in coordinates labeling matched pairs by V and endpoints by Bool. -/
def contract (H : SimpleGraph (V×Bool)) : LocalGraph V where
  mult x y := if x.1≠y.1 ∧ H.Adj x y then 1 else 0
  symm x y := by
    simp only [ne_comm (a:=x.1) (b:=y.1),H.adj_comm x y]
  loopless u i j := by simp

theorem contract_simple (H : SimpleGraph (V×Bool)) : (contract H).SignedSimple := by
  intro x y
  simp only [contract]
  split <;> simp

theorem matched_contract (H : SimpleGraph (V×Bool)) (paired : ∀v,H.Adj (v,false) (v,true)) :
    (contract H).matched=H := by
  ext x y
  rcases x with ⟨v,i⟩
  rcases y with ⟨u,j⟩
  by_cases h : u=v
  · subst u
    cases i <;> cases j <;> simp [matched,contract,paired,H.adj_comm (v,true) (v,false)]
  · by_cases edge : H.Adj (v,i) (u,j) <;> simp [matched,contract,Ne.symm h,edge]

end LocalGraph
end
end EdgeInducibility
