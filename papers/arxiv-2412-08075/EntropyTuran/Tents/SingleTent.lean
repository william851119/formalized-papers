import EntropyTuran.Tents.TentDensity

namespace EntropyTuran.Tents
open CliquePowers EntropyTuran.Extremal Finset Function
open scoped Classical
noncomputable section

/-- A map of partial graphs that embeds each source face into a target face
extends to a homomorphism of their uniform extensions (Proposition 6.2). -/
theorem map_extensions {U W : Type*} [DecidableEq U] [DecidableEq W] {k : ℕ}
    {M : Finset (Finset U)} {N : Finset (Finset W)}
    (ms : ∀ E ∈ M, E.card ≤ k) (ns : ∀ E ∈ N, E.card ≤ k)
    (f : U → W) (inj : Injective f) (faces : ∀ E ∈ M, ∃ D ∈ N, E.image f ⊆ D) :
    Hom (extension M k) (extension N k) := by
  let g (v : U) : ExtensionVertex N k := .inl (f v)
  have ph : PartialHom (generated M) (extension N k) g := by
    rintro E ⟨B,b,sub⟩
    obtain ⟨D,d,maps⟩ := faces B b
    refine ⟨(Sum.inl_injective.comp inj).injOn, extensionEdge k ⟨D,d⟩,
      mem_image_of_mem _ (mem_univ _),?_⟩
    intro w h
    obtain ⟨v,hv,rfl⟩ := mem_image.mp h
    exact inl_mem_disjSum.mpr (maps (mem_image_of_mem _ (sub hv)))
  obtain ⟨h,_,hh⟩ := (proposition6_2 ms (extension_uniform N ns) g).mp ph
  exact ⟨h,hh⟩

variable {k : ℕ} {blocks : Finset (Finset (Fin k))}

/-- The homomorphism in the proof of Theorem 1.7. A permutation puts the
distinguished block into a larger part of the destination; each singleton
goes into whichever part contains its image. -/
theorem single_tent_maps (part : BlockPartition blocks) (two : 2 ≤ blocks.card)
    (A : Finset (Fin k)) (size : A.card ≤ (k+1)/2) (rest : ∀ E ∈ blocks,E ≠ A → E.card=1)
    (D : Finset (Fin k)) (dn : D.Nonempty) (cn : Dᶜ.Nonempty) :
    Hom (extension (tentFaces blocks) k) (extension (twoTentFaces D) k) := by
  have capD : D.card ≤ k := by simpa using card_le_univ D
  have big : ∃ B ∈ ({D,Dᶜ} : Finset _), A.card ≤ B.card := by
    by_cases le : (k+1)/2 ≤ D.card
    · exact ⟨D,mem_insert_self _ _,size.trans le⟩
    · refine ⟨Dᶜ,by simp,?_⟩
      rw [card_compl,Fintype.card_fin]
      omega
  obtain ⟨B,hB,large⟩ := big
  obtain ⟨Y,sub,same⟩ := exists_subset_card_eq large
  obtain ⟨σ,perm⟩ := Equiv.Perm.exists_map_finset_eq A Y same.symm
  have each (E) (mem : E ∈ blocks) : ∃ C ∈ ({D,Dᶜ} : Finset _),∀ j ∈ E,σ j ∈ C := by
    by_cases e : E = A
    · subst E
      exact ⟨B,hB,fun j h => sub (perm ▸ mem_map_of_mem _ h)⟩
    · obtain ⟨v,rfl⟩ := card_eq_one.mp (rest E mem e)
      by_cases live : σ v ∈ D
      · exact ⟨D,mem_insert_self _ _,fun j h => mem_singleton.mp h ▸ live⟩
      · exact ⟨Dᶜ,by simp,fun j h => mem_singleton.mp h ▸ mem_compl.mpr live⟩
  obtain ⟨dest,num,eq⟩ := two_partition dn cn
  rw [←eq]
  let ψ := (Equiv.optionCongr σ)
  apply map_extensions (tentFaces_sizes part two) (tentFaces_sizes dest num.ge) ψ ψ.injective
  intro E he
  rcases mem_insert.mp he with rfl|h
  · refine ⟨baseFace k,mem_insert_self _ _,?_⟩
    intro x hx
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    obtain ⟨j,_,rfl⟩ := mem_map.mp hu
    exact mem_map_of_mem Embedding.some (mem_univ (σ j))
  · obtain ⟨C,hc,rfl⟩ := mem_image.mp h
    obtain ⟨E,he,inc⟩ := each C hc
    refine ⟨apexFace E,mem_insert_of_mem (mem_image_of_mem _ he),?_⟩
    intro x hx
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    cases u with
    | none => exact none_mem_insertNone
    | some v =>
      change some (σ v) ∈ insertNone E
      simpa [apexFace] using inc v (by simpa [apexFace] using hu)

/-- Theorem 1.7 for a partition with one part at most ⌈k/2⌉ and all
remaining parts of size one. -/
theorem theorem1_7 (hk : 2 ≤ k) (part : BlockPartition blocks) (two : 2 ≤ blocks.card)
    (A : Finset (Fin k)) (_mem : A ∈ blocks) (size : A.card ≤ (k+1)/2)
    (rest : ∀ E ∈ blocks,E ≠ A → E.card=1) :
    turanDensity (singlePattern (extension (tentFaces blocks) k)) k = (k.factorial:ℝ)/(k:ℝ)^k := by
  apply density_by_tents _ hk (singlePattern_uniform (extension_uniform _ (tentFaces_sizes part two)))
  · intro n G _ h D dn cn maps
    apply (singlePattern_homFree _ G).mp h
    exact (show Hom _ G from maps).comp (single_tent_maps part two A size rest D dn cn)
  · exact (singlePattern_homFree _ _).mpr (single_edge_avoids part two)

end
end EntropyTuran.Tents
