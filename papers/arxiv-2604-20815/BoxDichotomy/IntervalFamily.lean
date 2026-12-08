import BoxDichotomy.IntervalPairs
import BoxDichotomy.SizeSplit
namespace BoxDichotomy.Intervals
open Finset
open scoped Classical
noncomputable section
variable {P : Type*} {V : P→Type*}

structure System (P : Type*) (V : P→Type*) where
  lo : ∀i,V i→ℝ
  hi : ∀i,V i→ℝ
  valid : ∀i v,lo i v≤hi i v

namespace System
variable (A : System P V)
def meets (v : ∀i,V i) := ∃x : ℝ,∀i,A.lo i (v i)≤x ∧ x≤A.hi i (v i)
def free (t : ℕ) := ¬∃S : ∀i,Finset (V i),(∀i,(S i).card=t) ∧ ∀v,(∀i,v i∈S i)→A.meets v
abbrev Choice (A : System P V) := {v : ∀i,V i // A.meets v}
def number [Fintype P] [∀i,Fintype (V i)] := Fintype.card (Choice A)

def restrict (S : ∀i,Finset (V i)) : System P (fun i=>↥(S i)) where
  lo i v := A.lo i v
  hi i v := A.hi i v
  valid i v := A.valid i v

def away (l : P) : System {i : P // i≠l} (fun i=>V i.val) where
  lo i := A.lo i
  hi i := A.hi i
  valid i := A.valid i

def bot [Fintype P] [Nonempty P] (w : A.Choice) := univ.sup' univ_nonempty (fun i=>A.lo i (w.val i))
def top [Fintype P] [Nonempty P] (w : A.Choice) := univ.inf' univ_nonempty (fun i=>A.hi i (w.val i))

theorem probe [Fintype P] [Nonempty P] (w : A.Choice) (x : ℝ) :
    A.bot w≤x ∧ x≤A.top w ↔ ∀i,A.lo i (w.val i)≤x ∧ x≤A.hi i (w.val i) := by
  simp only [bot,top,sup'_le_iff,le_inf'_iff,mem_univ,true_implies]
  exact ⟨fun h i=>⟨h.1 i,h.2 i⟩, fun h=>⟨fun i=>(h i).1,fun i=>(h i).2⟩⟩

theorem validIntersection [Fintype P] [Nonempty P] (w : A.Choice) : A.bot w≤A.top w := by
  obtain ⟨x,h⟩ := w.prop
  have v := (A.probe w x).mpr h
  exact v.1.trans v.2

variable [Fintype P] [∀i,Fintype (V i)] (l : P)
def adjacent [Nonempty {i : P // i≠l}] :=
  overlaps (A.away l).bot (A.away l).top (A.lo l) (A.hi l)

omit [∀i,Fintype (V i)] in
theorem adjacent_iff [Nonempty {i : P // i≠l}] (w : (A.away l).Choice) (y : V l) :
    A.adjacent l w y ↔ ∀i : {i : P // i≠l}, A.lo i (w.val i)≤A.hi l y ∧ A.lo l y≤A.hi i (w.val i) := by
  change (_ ≤ _ ∧ _ ≤ _) ↔ _
  simp only [bot,top,sup'_le_iff,le_inf'_iff,mem_univ,true_implies]
  exact ⟨fun h i=>⟨h.1 i,h.2 i⟩,fun h=>⟨fun i=>(h i).1,fun i=>(h i).2⟩⟩

omit [Fintype P] [∀i,Fintype (V i)] in
theorem extend_common (v : ∀i,V i) (pre : (A.away l).meets (fun i=>v i.val))
    (hit : ∀i : {i : P // i≠l},A.lo i (v i)≤A.hi l (v l) ∧ A.lo l (v l)≤A.hi i (v i)) : A.meets v := by
  obtain ⟨x,h⟩ := pre
  let y := max (A.lo l (v l)) (min x (A.hi l (v l)))
  refine ⟨y,fun i=>?_⟩
  by_cases eq : i=l
  · subst i; exact ⟨le_max_left ..,max_le (A.valid ..) (min_le_right ..)⟩
  · let j : {i : P // i≠l} := ⟨i,eq⟩
    exact ⟨(le_min (h j).1 (hit j).1).trans (le_max_right ..),
      max_le (hit j).2 ((min_le_left ..).trans (h j).2)⟩

theorem number_adjacent [Nonempty {i : P // i≠l}] : A.number=incidences (A.adjacent l) := by
  classical
  let e := Equiv.piSplitAt l V
  let Z := {z : (A.away l).Choice × V l // A.adjacent l z.1 z.2}
  let forward (v : A.Choice) : Z := by
    let x := v.prop.choose
    have h := v.prop.choose_spec
    let w : (A.away l).Choice := ⟨(e v.val).2,⟨x,fun i=>h i⟩⟩
    exact ⟨(w,(e v.val).1),(A.adjacent_iff l w _).mpr (fun i=>⟨(h i).1.trans (h l).2,(h l).1.trans (h i).2⟩)⟩
  let backward (z : Z) : A.Choice := by
    let v := e.symm (z.val.2,z.val.1.val)
    have parts := e.apply_symm_apply (z.val.2,z.val.1.val)
    have first : v l=z.val.2 := congrArg Prod.fst parts
    have rest (i : {i : P // i≠l}) : v i=z.val.1.val i := congrFun (congrArg Prod.snd parts) i
    refine ⟨v,A.extend_common l v ?_ ?_⟩
    · obtain ⟨x,h⟩ := z.val.1.prop
      exact ⟨x,fun i=>by change A.lo i (v i)≤x ∧ x≤A.hi i (v i); rw [rest]; exact h i⟩
    · intro i
      rw [first,rest]
      exact (A.adjacent_iff l _ _).mp z.prop i
  let E : A.Choice ≃ Z := {
    toFun := forward
    invFun := backward
    left_inv v := by apply Subtype.ext; exact e.symm_apply_apply v.val
    right_inv z := by
      apply Subtype.ext
      apply Prod.ext
      · apply Subtype.ext; exact congrArg Prod.snd (e.apply_symm_apply (z.val.2,z.val.1.val))
      · exact congrArg Prod.fst (e.apply_symm_apply (z.val.2,z.val.1.val)) }
  simpa only [number,incidences,Z,Fintype.card_subtype,card_filter,Fintype.sum_prod_type] using Fintype.card_congr E

end System
end
end BoxDichotomy.Intervals
