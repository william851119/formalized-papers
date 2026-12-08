import EdgeInducibility.LocalDensity
import EdgeInducibility.LocalMatching
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fin.VecNotation

namespace EdgeInducibility.LocalGraph
open Finset
open scoped Classical
noncomputable section
variable {V : Type*}

/-- The two nonmatching edges in the contracted six-vertex path, with opposite
signs at its middle vertex (Figure 4). -/
def pathThree : LocalGraph (Fin 3) where
  mult x y := if (x=(0,true) ∧ y=(1,false)) ∨ (y=(0,true) ∧ x=(1,false)) ∨
      (x=(1,true) ∧ y=(2,false)) ∨ (y=(1,true) ∧ x=(2,false)) then 1 else 0
  symm x y := by
    split_ifs <;> tauto
  loopless v i j := by fin_cases v <;> cases i <;> cases j <;> decide

def Single (G : LocalGraph V) (x y : V) (s t : Bool) :=
  ∀ i j,G.mult (x,i) (y,j)=if i=s ∧ j=t then 1 else 0

def Null (G : LocalGraph V) (x y : V) := ∀i j,G.mult (x,i) (y,j)=0

theorem Single.reverse {G : LocalGraph V} {x y : V} {s t : Bool} (h : G.Single x y s t) :
    G.Single y x t s := by intro i j; rw [G.symm,h]; simp only [and_comm]

theorem Null.reverse {G : LocalGraph V} {x y : V} (h : G.Null x y) : G.Null y x := by
  intro i j; rw [G.symm,h]

theorem Single.ne {G : LocalGraph V} {x y : V} {s t : Bool} (h : G.Single x y s t) : x≠y := by
  rintro rfl
  have := h s t
  simp [G.loopless] at this

theorem Single.unique {G : LocalGraph V} {x y : V} {s t i j : Bool}
    (p : G.Single x y s t) (q : G.Single x y i j) : s=i ∧ t=j := by
  have eq := (p s t).symm.trans (q s t)
  split_ifs at eq <;> simp_all

theorem Single.not_null {G : LocalGraph V} {x y : V} {s t : Bool}
    (h : G.Single x y s t) : ¬G.Null x y := by
  intro empty
  have he := h s t
  rw [empty s t] at he
  simp at he

theorem Single.toIso {W : Type*} {G : LocalGraph V} {H : LocalGraph W} (e : Iso G H) {x y : V} {s t : Bool}
    (h : G.Single x y s t) : H.Single (e.vertex x) (e.vertex y) (e.signs x s) (e.signs y t) := by
  intro i j
  simpa only [Equiv.apply_symm_apply,Equiv.symm_apply_eq] using
    (e.preserves x y ((e.signs x).symm i) ((e.signs y).symm j)).symm.trans (h _ _)

/-- An ordered induced local path, with its middle vertex first and its negative-end
neighbor second. The two outside vertices are nonadjacent. -/
structure Wedge (G : LocalGraph V) (c u v : V) : Prop where
  negative : ∃i,G.Single c u false i
  positive : ∃j,G.Single c v true j
  missing : G.Null u v

theorem Wedge.ends_ne {G : LocalGraph V} {c u v : V} (h : G.Wedge c u v) : u≠v := by
  rintro rfl
  obtain ⟨i,p⟩ := h.negative
  obtain ⟨j,q⟩ := h.positive
  exact Bool.false_ne_true (p.unique q).1

private theorem pull_null {W : Type*} {G : LocalGraph V} {H : LocalGraph W} (e : Iso G H)
    {x y : V} (h : G.Null x y) : H.Null (e.vertex x) (e.vertex y) := by
  intro i j
  simpa using (e.preserves x y ((e.signs x).symm i) ((e.signs y).symm j)).symm.trans (h _ _)

theorem wedge_of_copy [Fintype V] {G : LocalGraph V} {S : Finset V} (copy : S∈copySets pathThree G) :
    ∃ c u v, S={c,u,v} ∧ G.Wedge c u v := by
  obtain ⟨e⟩ := mem_copySets.mp copy
  have neg : pathThree.Single 1 0 false true := by intro i j; cases i <;> cases j <;> decide
  have pos : pathThree.Single 1 2 true false := by intro i j; cases i <;> cases j <;> decide
  have non : pathThree.Null 0 2 := by intro i j; cases i <;> cases j <;> decide
  let f (i : Fin 3) := (e.vertex i).val
  have n : G.Single (f 1) (f 0) (e.signs 1 false) (e.signs 0 true) := neg.toIso e
  have p : G.Single (f 1) (f 2) (e.signs 1 true) (e.signs 2 false) := pos.toIso e
  have empty : G.Null (f 0) (f 2) := pull_null e non
  have all : S={f 1,f 0,f 2} := by
    ext x
    simp only [mem_insert,mem_singleton]
    constructor
    · intro hx
      obtain ⟨i,hi⟩ := e.vertex.surjective (⟨x,hx⟩ : S)
      have hi' : x=f i := (congrArg Subtype.val hi).symm
      fin_cases i <;> tauto
    · rintro (rfl|rfl|rfl) <;> exact (e.vertex _).property
  have diff : e.signs 1 false≠e.signs 1 true := (e.signs 1).injective.ne Bool.false_ne_true
  cases hn : e.signs 1 false <;> cases hp : e.signs 1 true <;> simp_all only [ne_eq,not_true_eq_false]
  · exact ⟨f 1,f 0,f 2,rfl,⟨_,n⟩,⟨_,p⟩,empty⟩
  · exact ⟨f 1,f 2,f 0,by ext z; simp [or_left_comm,or_comm],
      ⟨_,p⟩,⟨_,n⟩,empty.reverse⟩
end
end EdgeInducibility.LocalGraph
