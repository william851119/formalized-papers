import BoxDichotomy.Separation
import BoxDichotomy.Incidence

namespace BoxDichotomy
open Finset
open scoped Classical
noncomputable section
variable {P : Type*} [Fintype P]

def separatedCounts (n : P→ℕ) (t : ℕ) : Set ℕ :=
  {m | ∃ B : Family P (fun i=>Fin (n i)),Separated B ∧ Free B t ∧ edgeCount B=m}

def separatedZ (n : P→ℕ) (t : ℕ) := sSup (separatedCounts n t)

/-- Proposition 4.6. Enlarging the variable intervals and separating the
fixed hyperplanes preserves the complete labelled intersection hypergraph. -/
theorem proposition4_6_eq (n : P→ℕ) (t : ℕ) : z canonical n t=separatedZ n t := by
  apply congrArg sSup
  ext m
  constructor
  · rintro ⟨B,dir,free,eq⟩
    refine ⟨separate B,separate_separated B dir,?_,?_⟩
    · exact (free_congr _ _ (separate_edge B dir) _).mpr free
    · exact (edgeCount_congr _ _ (separate_edge B dir)).trans eq
  · rintro ⟨B,sep,free,eq⟩
    exact ⟨B,sep.1,free,eq⟩

/-- A canonical bound in one dimension per part also bounds any direction
pattern in which each coordinate is absent from at most one part. -/
theorem canonical_transfer {D : Type*} [Fintype D] [Nontrivial D] [Nonempty P]
    {F : P→Finset D} {n : P→ℕ} {t : ℕ} (nc : ¬TwoCoherent F)
    (unique : ∀ (a : D) (i j : P),a∉F i→a∉F j→i=j) :
    z F n t≤z (canonical (P:=P)) n t := by
  obtain ⟨f,hf⟩ := canonical_coordinates F nc unique
  apply z_le
  intro B dir free
  let C : Family P (fun i=>Fin (n i)) := fun i v=>completeBox f i (B i v)
  have d : HasDirections C canonical := fun i v=>completeBox_dir f i (B i v)
    (fun a=>by rw [dir i v]; exact hf i a)
  have same := completeBox_edge f B
  rw [←edgeCount_congr C B same]
  exact le_z C d ((free_congr C B same t).mpr free)

end
end BoxDichotomy
