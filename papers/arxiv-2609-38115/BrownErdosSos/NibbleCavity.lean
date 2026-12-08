import BrownErdosSos.NibbleLocal

namespace BrownErdosSos.Nibble
open Finset
open scoped Classical
noncomputable section
variable {X I : Type*}

def Factors.drop (H : Factors X I) (i : I) : Factors X I := {H with factors := H.factors.erase i}

/-- The three bounded-neighborhood separation conditions used by a finite number
of rounds. Removing the root splits its incident branches; removing a conflict
splits its members. -/
def Factors.separated (H : Factors X I) (T : ℕ) := ∀r∈H.edges,∀q≤T,
  ((H.incident r : Finset I) : Set I).Pairwise (fun i j=>
    Disjoint ((H.cut r).ball q ((H.scope i).erase r)) ((H.cut r).ball q ((H.scope j).erase r))) ∧
  ∀i∈H.incident r,H.resource i=false →
    (((H.scope i).erase r : Finset X) : Set X).Pairwise (fun x y=>
      Disjoint ((H.cut r).ball q {x}) ((H.cut r).ball q {y})) ∧
    ∀x∈(H.scope i).erase r,r∉(H.drop i).ball q {x}

theorem Factors.step_drop (H : Factors X I) (i : I) (mode : H.resource i=false) (r : X) (scope : r∈H.scope i)
    (A B C : Finset X) (a : r∉A) (b : r∉B) : H.step A B C=(H.drop i).step A B C := by
  ext e
  by_cases eq : e=r
  · subst e; simp [mem_step,a,b]
  have protect : H.protect e (A∪B) ↔ (H.drop i).protect e (A∪B) := by
    constructor
    · exact fun h j mem hit=>h j (mem_of_mem_erase mem) hit
    · intro h j mem hit
      by_cases same : j=i
      · subst j
        simp only [ready,mode,Bool.false_eq_true,if_false]
        intro within
        exact (mem_union.mp (within (mem_erase.mpr ⟨Ne.symm eq,scope⟩))).elim a b
      · exact h j (mem_erase.mpr ⟨same,mem⟩) hit
  simp only [mem_step,protect,drop]

theorem Factors.run_drop (H : Factors X I) (i : I) (mode : H.resource i=false) (r : X) (scope : r∈H.scope i)
    (B C : ℕ→Finset X) (q : ℕ) (never : ∀s<q,r∉B s) : H.run B C q=(H.drop i).run B C q := by
  induction q with
  | zero => rfl
  | succ q ih =>
    have a : r∉H.run B C q := by
      intro hit
      obtain ⟨s,hs,h⟩ := H.proposal_needed B C q r hit
      exact never s (by omega) h
    change H.step _ _ _=(H.drop i).step _ _ _
    rw [H.step_drop i mode r scope _ _ _ a (never q (by omega)),ih (fun s hs=>never s (by omega))]

/-- For a child of a deleted conflict, forcing the root's proposal history to zero
has no effect within the available number of rounds. -/
theorem Factors.cavity_child (H : Factors X I) (r : X) (i : I) (mode : H.resource i=false) (root : r∈H.scope i)
    (q : ℕ) {x : X} (far : r∉(H.drop i).ball q {x}) (B C : ℕ→Finset X) :
    x∈(H.cut r).run B C q ↔ x∈(H.drop i).run B C q := by
  rw [←H.run_cut r B C q,H.run_drop i mode r root _ C q (fun s _=>notMem_erase r (B s))]
  apply (H.drop i).run_local q {x} _ _ _ _ _ _ x (mem_singleton_self _)
  · intro s _ y hy
    have ne : y≠r := fun eq=>far (eq ▸ hy)
    simp [ne]
  · exact fun _ _ _ _=>Iff.rfl

end
end BrownErdosSos.Nibble
