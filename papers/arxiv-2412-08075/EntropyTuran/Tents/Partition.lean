import EntropyTuran.Tents.TwoTent
import EntropyTuran.Extremal.Basic

namespace EntropyTuran.Tents
open CliquePowers Finset Extremal
open scoped Classical
noncomputable section
variable {k : ℕ}

/-- A set partition of the labeled base. Its block sizes are the parts of λ. -/
structure BlockPartition (blocks : Finset (Finset (Fin k))) : Prop where
  nonempty : ∀ D ∈ blocks, D.Nonempty
  disjoint : ∀ D ∈ blocks, ∀ E ∈ blocks, D ≠ E → Disjoint D E
  cover : ∀ i, ∃ D ∈ blocks, i ∈ D

/-- The generating faces of the tent consist of the full base and the apex
joined to each block of the base partition. -/
def tentFaces (blocks : Finset (Finset (Fin k))) := insert (baseFace k) (blocks.image apexFace)

theorem BlockPartition.proper {blocks : Finset (Finset (Fin k))} (P : BlockPartition blocks)
    (two : 2 ≤ blocks.card) {D} (mem : D ∈ blocks) : D ≠ univ := by
  rintro rfl
  have sub : blocks ⊆ {univ} := by
    intro E he
    by_contra outside
    have ne : E ≠ univ := by simpa using outside
    obtain ⟨i,hi⟩ := P.nonempty E he
    exact disjoint_left.mp (P.disjoint E he univ mem ne) hi (mem_univ i)
  have bound := card_le_card sub
  simp at bound
  omega

theorem tentFaces_sizes {blocks : Finset (Finset (Fin k))} (P : BlockPartition blocks)
    (two : 2 ≤ blocks.card) : ∀ E ∈ tentFaces blocks, E.card ≤ k := by
  intro E h
  rcases mem_insert.mp h with rfl | h
  · simp [baseFace]
  · obtain ⟨D,hD,rfl⟩ := mem_image.mp h
    have lt := card_lt_card (ssubset_univ_iff.mpr (P.proper two hD))
    simp only [card_univ,Fintype.card_fin] at lt
    simpa [apexFace] using lt

/-- All relabelings of one forbidden finite hypergraph. -/
def singlePattern {U : Type*} [Fintype U] [DecidableEq U] (A : Finset (Finset U)) : Family :=
  fun n B => ∃ e : U ≃ Fin n, B = relabel A e

theorem singlePattern_homFree {U V : Type*} [Fintype U] [DecidableEq U] [DecidableEq V]
    (A : Finset (Finset U)) (B : Finset (Finset V)) : HomFree (singlePattern A) B ↔ ¬Hom A B := by
  constructor
  · intro free maps
    let e := Fintype.equivFin U
    exact free _ _ ⟨e,rfl⟩ (maps.comp (embeds_relabel_back A e).hom)
  · rintro free n S ⟨e,rfl⟩ maps
    exact free (maps.comp (embeds_relabel_forward A e).hom)

end
end EntropyTuran.Tents
