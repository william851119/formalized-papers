import BrownErdosSos.Growth
import BrownErdosSos.CyclePieces

namespace BrownErdosSos.EvenUpper
open Finset
open scoped Classical
noncomputable section
variable {V : Type*}

/-- An ordered seed diamond followed by rounds, each adding a main
edge and an auxiliary edge through different candidate sets. -/
inductive Run (V : Type*) where
  | root (a b : Finset V)
  | step (prev : Run V) (e f : Finset V)

namespace Run
def main : Run V → Graph V
  | .root a b => {b,a}
  | .step P e _ => insert e P.main
def sides : Run V → Graph V
  | .root _ _ => ∅
  | .step P _ f => insert f P.sides
def last : Run V → Finset V
  | .root _ b => b
  | .step _ e _ => e
def prior : Run V → Graph V
  | .root a _ => {a}
  | .step P _ _ => P.main
def diamond : Run V → Graph V
  | .root a b => {b,a}
  | .step P _ _ => P.diamond
def all (P : Run V) := P.main∪P.sides

@[simp] theorem main_eq (P : Run V) : P.main=insert P.last P.prior := by cases P <;> rfl
theorem main_sub (P : Run V) : P.main⊆P.all := subset_union_left
theorem sides_sub (P : Run V) : P.sides⊆P.all := subset_union_right
@[simp] theorem root_all (a b : Finset V) : (root a b).all={b,a} := by simp [all,main,sides]
theorem step_all (P : Run V) (e f : Finset V) : (step P e f).all=insert f (insert e P.all) := by
  ext x; simp only [all,main,sides,mem_union,mem_insert]; tauto
end Run

structure Candidate (P : Run V) (t : ℕ) (q : Finset V) : Prop where
  size : q.card=t
  inside : q⊆vertices P.main
  newPoint : (q∩(P.last\vertices P.prior)).Nonempty
  oldPoint : (q∩(vertices P.prior\P.last)).Nonempty

structure Extension (H : Graph V) (t : ℕ) (P : Run V) (e f : Finset V) : Prop where
  main_mem : e∈H
  side_mem : f∈H
  new_main : e∉P.all
  new_side : f∉P.all
  different : e≠f
  candidates : ∃q s,Candidate P t q ∧ Candidate P t s ∧ q≠s ∧ q⊆e ∧ s⊆f

inductive Legal (H : Graph V) (t : ℕ) : Run V → Prop where
  | root {a b : Finset V} (ha : a∈H) (hb : b∈H) (ne : b≠a)
      (meet : (b∩a).card=t) : Legal H t (.root a b)
  | step {P : Run V} {e f : Finset V} (old : Legal H t P) (add : Extension H t P e f) :
      Legal H t (.step P e f)

variable {H : Graph V} {t d k : ℕ} {P : Run V}

theorem Legal.inside (h : Legal H t P) : P.all⊆H := by
  induction h with
  | root ha hb _ _ => rw [Run.root_all]; exact insert_subset hb (singleton_subset_iff.mpr ha)
  | step _ add ih => rw [Run.step_all]; exact insert_subset add.side_mem (insert_subset add.main_mem ih)

theorem Legal.sizes (h : Legal H t P) :
    2≤P.main.card ∧ P.sides.card+2=P.main.card ∧ Disjoint P.main P.sides := by
  induction h with
  | root ha hb ne meet => simp [Run.main,Run.sides,ne]
  | @step P e f h add ih =>
    have ef := add.different
    have em : e∉P.main := fun v=>add.new_main (P.main_sub v)
    have fs : f∉P.sides := fun v=>add.new_side (P.sides_sub v)
    simp only [Run.main,Run.sides,card_insert_of_notMem em,card_insert_of_notMem fs]
    refine ⟨by omega,by omega,disjoint_left.mpr ?_⟩
    intro x x1 x2
    rcases mem_insert.mp x1 with rfl|hx
    · rcases mem_insert.mp x2 with eq|old
      · exact ef eq
      · exact add.new_main (P.sides_sub old)
    · rcases mem_insert.mp x2 with rfl|old
      · exact add.new_side (P.main_sub hx)
      · exact disjoint_left.mp ih.2.2 hx old

theorem Legal.total_size (h : Legal H t P) : P.all.card=2*P.main.card-2 := by
  obtain ⟨_,eq,dis⟩ := h.sizes
  rw [Run.all,card_union_of_disjoint dis]; omega

/-- The greedy process terminates because every extension uses two
previously unused edges of the given finite hypergraph. -/
theorem Legal.terminal {P : Run V} (h : Legal H t P) :
    ∃Q : Run V,Legal H t Q ∧ Q.diamond=P.diamond ∧ ¬∃e f,Extension H t Q e f := by
  by_cases stop : ¬∃e f,Extension H t P e f
  · exact ⟨P,h,rfl,stop⟩
  push Not at stop
  obtain ⟨e,f,add⟩ := stop
  exact Legal.terminal (P:=P.step e f) (h.step add)
termination_by H.card-P.all.card
decreasing_by
  have size := card_le_card (h.step add).inside
  have fe : f∉insert e P.all := by simpa [add.different.symm] using add.new_side
  rw [Run.step_all,card_insert_of_notMem fe,card_insert_of_notMem add.new_main] at size ⊢
  omega

/-- Every choice of auxiliary edges can be put after the whole main
list in a valid growth order. -/
theorem Legal.growth (h : Legal H t P) {U : Graph V} (us : U⊆P.sides) :
    Growth t (P.main∪U) := by
  induction h generalizing U with
  | @root a b ha hb ne meet =>
    have empty : U=∅ := subset_empty.mp us
    simp only [empty,union_empty,Run.main]
    exact (Growth.one a).add (by simpa using ne) (by simpa using meet.ge)
  | @step P e f old add ih =>
    obtain ⟨q,s,cq,cs,_,qe,sf⟩ := add.candidates
    let U' := U.erase f
    have sub : U'⊆P.sides := fun x hx=>
      mem_of_mem_insert_of_ne (us (mem_of_mem_erase hx)) (ne_of_mem_erase hx)
    have oldB := ih sub
    have oldSub : P.main∪U'⊆P.all := union_subset_union Subset.rfl sub
    have next := oldB.attach_set (fun v=>add.new_main (oldSub v)) cq.size
      (cq.inside.trans (vertices_mono subset_union_left)) qe
    by_cases used : f∈U
    · have fu : f∉insert e (P.main∪U') := fun h=>by
        rcases mem_insert.mp h with eq|old
        · exact add.different eq.symm
        · exact add.new_side (oldSub old)
      have both := next.attach_set fu cs.size
        (cs.inside.trans (vertices_mono (subset_union_left.trans (subset_insert ..)))) sf
      have eq : (Run.step P e f).main∪U=insert f (insert e (P.main∪U')) := by
        ext x
        simp only [Run.main,U',mem_insert,mem_union,mem_erase]
        grind
      exact eq ▸ both
    · simpa [Run.main,U',erase_eq_of_notMem used,insert_union] using next

theorem Legal.all_growth (h : Legal H t P) : Growth t P.all := h.growth Subset.rfl

theorem claim2_7 (h : Legal H t P) (un : Uniform H (d+t)) (hk : 0<k)
    (free : Free H (d*k+t) k) : P.all.card<k := by
  by_contra! many
  obtain ⟨_,B,sub,cc,span⟩ := h.all_growth.realizes (un.mono h.inside) hk many
  exact span.not_gt (free B (sub.trans h.inside) cc)

/-- Claim 2.8 for a main prefix and an arbitrary subset of its auxiliary edges. -/
theorem claim2_8 (h : Legal H t P) (un : Uniform H (d+t)) (hk : 0<k)
    (free : Free H (d*k+t) k) (clean : Clean H d t k) {U : Graph V} (us : U⊆P.sides) :
    (vertices (P.main∪U)).card=d*(P.main∪U).card+t :=
  ((h.growth us).tight ((union_subset_union Subset.rfl us).trans h.inside) un hk free clean).2

/-- The optional auxiliary edge of the next round is allowed even when
its corresponding main edge has not yet been included. -/
theorem claim2_8_next (h : Legal H t P) {e f} (add : Extension H t P e f)
    (un : Uniform H (d+t)) (hk : 0<k) (free : Free H (d*k+t) k) (clean : Clean H d t k)
    {U : Graph V} (us : U⊆P.sides) :
    (vertices (insert f (P.main∪U))).card=d*(insert f (P.main∪U)).card+t := by
  obtain ⟨_,s,_,cs,_,_,sf⟩ := add.candidates
  have sub : P.main∪U⊆P.all := union_subset_union Subset.rfl us
  have gr := (h.growth us).attach_set (fun v=>add.new_side (sub v)) cs.size
    (cs.inside.trans (vertices_mono subset_union_left)) sf
  exact (gr.tight (insert_subset add.side_mem (sub.trans h.inside)) un hk free clean).2

end
end BrownErdosSos.EvenUpper
