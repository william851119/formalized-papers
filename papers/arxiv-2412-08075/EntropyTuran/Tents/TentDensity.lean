import EntropyTuran.Tents.Partition
import EntropyTuran.Tents.TentBound
import EntropyTuran.Extremal.Main

namespace EntropyTuran.Tents
open CliquePowers EntropyTuran.Extremal Finset Function
open scoped Classical
noncomputable section
variable {k : ℕ}

theorem singlePattern_uniform {U : Type*} [Fintype U] [DecidableEq U] {A : Finset (Finset U)}
    (uni : Uniform A k) : ∀ n B, singlePattern A n B → Uniform B k := by
  rintro n _ ⟨e,rfl⟩ E h
  obtain ⟨F,hF,rfl⟩ := mem_image.mp h
  rw [card_image_of_injective _ e.injective,uni _ hF]

theorem two_partition {D : Finset (Fin k)} (ne : D.Nonempty) (cn : Dᶜ.Nonempty) :
    BlockPartition {D,Dᶜ} ∧ ({D,Dᶜ} : Finset _).card = 2 ∧ tentFaces {D,Dᶜ} = twoTentFaces D := by
  have diff : D ≠ Dᶜ := by
    obtain ⟨a,ha⟩ := ne
    exact fun eq => (mem_compl.mp (eq ▸ ha)) ha
  refine ⟨⟨?_,?_,?_⟩,by simp [diff],by simp [tentFaces,twoTentFaces]⟩
  · intro B h
    rcases mem_insert.mp h with rfl|h
    · exact ne
    · exact mem_singleton.mp h ▸ cn
  · intro A h B j diff
    simp only [mem_insert,mem_singleton] at h j
    rcases h with rfl|rfl <;> rcases j with rfl|rfl <;> simp_all
    · exact disjoint_left.mpr (fun x hx hy => mem_compl.mp hy hx)
    · exact disjoint_left.mpr (fun x hx hy => mem_compl.mp hx hy)
  · intro j
    by_cases live : j∈D
    · exact ⟨D,mem_insert_self _ _, live⟩
    · exact ⟨Dᶜ,by simp,mem_compl.mpr live⟩

/-- Every pair of vertices in the base together with the apex belongs to
some common partial face, so the single k-edge admits no tent homomorphism. -/
theorem single_edge_avoids {blocks : Finset (Finset (Fin k))} (part : BlockPartition blocks)
    (two : 2 ≤ blocks.card) : ¬ Hom (extension (tentFaces blocks) k) ({univ} : Finset (Finset (Fin k))) := by
  rintro ⟨f,hf⟩
  let g (z : Option (Fin k)) := f (.inl z)
  have uni : Uniform ({univ} : Finset (Finset (Fin k))) k := by simp [Uniform]
  have ph := (proposition6_2 (tentFaces_sizes part two) uni g).mpr ⟨f,fun _=>rfl,hf⟩
  have base := (ph (baseFace k) ⟨_,mem_insert_self _ _,Subset.rfl⟩).1
  have diff (j : Fin k) : g none ≠ g (some j) := by
    obtain ⟨D,mem,hj⟩ := part.cover j
    have p := (ph (apexFace D) ⟨_,mem_insert_of_mem (mem_image_of_mem _ mem),Subset.rfl⟩).1
    intro eq
    have bad : none = some j := p (by simp [apexFace]) (by simpa [apexFace] using hj) eq
    cases bad
  have inj : Injective g := by
    rintro (_|x) (_|y) h
    · rfl
    · exact (diff y h).elim
    · exact (diff x h.symm).elim
    · exact base (mem_map_of_mem _ (mem_univ x)) (mem_map_of_mem _ (mem_univ y)) h
  have count := Fintype.card_le_of_injective g inj
  simp at count

def twoTentFamily (k : ℕ) : Family := fun n B => ∃ D : Finset (Fin k), D.Nonempty ∧ Dᶜ.Nonempty ∧
  singlePattern (extension (twoTentFaces D) k) n B

theorem twoTent_homFree {V : Type*} [DecidableEq V] (G : Finset (Finset V)) :
    HomFree (twoTentFamily k) G ↔ TwoTentFree G k := by
  constructor
  · intro free D ne cn
    exact (singlePattern_homFree _ _).mp (fun n H h => free n H ⟨D,ne,cn,h⟩)
  · rintro free n H ⟨D,ne,cn,h⟩
    exact (singlePattern_homFree _ _).mpr (free D ne cn) n H h

theorem twoTentFamily_uniform (k : ℕ) : ∀ n B, twoTentFamily k n B → Uniform B k := by
  rintro n B ⟨D,ne,cn,h⟩
  obtain ⟨part,card,faces⟩ := two_partition ne cn
  rw [←faces] at h
  exact singlePattern_uniform (extension_uniform _ (tentFaces_sizes part card.ge)) n B h

/-- The density conclusion common to Theorems 1.6 and 1.7. -/
theorem density_by_tents (F : Family) (hk : 2 ≤ k) (uniform : ∀ n B,F n B → Uniform B k)
    (free : ∀ {n : ℕ} (G : Finset (Finset (Fin n))),Uniform G k → HomFree F G → TwoTentFree G k)
    (one : HomFree F ({univ} : Finset (Finset (Fin k)))) :
    turanDensity F k = (k.factorial:ℝ)/(k:ℝ)^k := by
  rw [theorem1_5 F k uniform]
  apply le_antisymm
  · unfold blowupSup
    refine csSup_le (s:=Spectral.radiusValues k (Extremal.allowed F k)) ⟨0,Or.inl rfl⟩ ?_
    rintro x (rfl|⟨n,G,⟨uni,h⟩,rfl⟩)
    · positivity
    · exact twoTent_radius uni (free G uni h) ⟨0,by omega⟩
  · rw [←single_edge_radius k (by omega)]
    exact radius_le_blowupSup (by simp [Uniform]) one

/-- Theorem 1.6. The family consists of all two-part tents, up to relabeling. -/
theorem theorem1_6 (k : ℕ) (hk : 2 ≤ k) :
    turanDensity (twoTentFamily k) k = (k.factorial:ℝ)/(k:ℝ)^k := by
  apply density_by_tents _ hk (twoTentFamily_uniform k) (fun G _ => (twoTent_homFree G).mp)
  apply (twoTent_homFree _).mpr
  intro D ne cn
  obtain ⟨part,card,faces⟩ := two_partition ne cn
  rw [←faces]
  exact single_edge_avoids part card.ge

end
end EntropyTuran.Tents
