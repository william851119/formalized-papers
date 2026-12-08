import HypergraphJoints.ConeMaximum
import KKEntropy.PartialShadow

namespace HypergraphJoints.Cone
open Finset Function KKEntropy.Questions
open scoped Classical
noncomputable section
variable {d t : ℕ} {V : Type} [Fintype V]

/-- The complete codimension-one hypergraph on d vertices. -/
def facets (d : ℕ) := univ.image (fun j : Fin d => univ.erase j)

theorem facets_noIsolates (hd : 2≤d) : NoIsolates (facets d) := by
  intro j
  haveI : Nontrivial (Fin d) := Fin.nontrivial_iff_two_le.mpr hd
  obtain ⟨i,ne⟩:=exists_ne j
  exact ⟨_,mem_image_of_mem _ (mem_univ i),by simpa using ne.symm⟩

theorem cone_facet (t : ℕ) (j : Fin d) :
    coneEdge t (univ.erase j)=univ.erase (Sum.inl j) := by
  ext z
  cases z <;> simp [coneEdge]

def facetEdges (d t : ℕ) (G : Finset (Finset V)) :=
  G.filter (fun E=>E.card=d+t-1)

/-- A coned complete codimension-one pattern gives at least d contained
facets of the supporting set. Other edge sizes in the host are harmless. -/
theorem facets_partialShadow (G : Finset (Finset V)) :
    PartialShadow (supports (facets d) t G) (facetEdges d t G) d := by
  intro D hD
  obtain ⟨σ,eq,inc⟩:=mem_supports.mp hD
  let f := fun i : Fin d=>D.erase (σ (Sum.inl i))
  have inside (i : Fin d) : σ (Sum.inl i)∈D := eq ▸ mem_map_of_mem σ (mem_univ _)
  have inject : Injective f := by
    intro i j eq
    exact Sum.inl.inj (σ.injective (D.erase_injOn (inside i) (inside j) eq))
  calc
    d = (univ.image f).card := by rw [card_image_of_injective _ inject,card_univ,Fintype.card_fin]
    _ ≤ _ := by
      apply card_le_card
      rintro E hE
      obtain ⟨i,_,rfl⟩:=mem_image.mp hE
      have edge := inc (univ.erase i) (mem_image_of_mem _ (mem_univ i))
      rw [cone_facet,map_erase,eq] at edge
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨edge,by
        change (D.erase _).card=_
        rw [card_erase_of_mem (inside i),support_card hD]⟩,erase_subset ..⟩

/-- Conversely choose d distinct removable vertices and place the remaining
t vertices in the common part of the cone. -/
theorem supports_of_partialShadow (hd : 0<d) {A G : Finset (Finset V)}
    (size : ∀D∈A,D.card=d+t) (inc : PartialShadow A (facetEdges d t G) d) :
    A⊆supports (facets d) t G := by
  obtain ⟨M,good⟩:=partial_marking (k:=t) hd
    (fun D hD=> (size D hD).trans (Nat.add_comm ..))
    (fun E hE=> (mem_filter.mp hE).2.trans (by omega)) inc
  intro D hD
  let P : A := ⟨D,hD⟩
  let l := (Fintype.equivFinOfCardEq (α:=↥(P.val\M.mark P))
    ((Fintype.card_coe _).trans (M.other P))).symm
  let r := (Fintype.equivFinOfCardEq (α:=↥(M.mark P)) ((Fintype.card_coe _).trans (M.marked P))).symm
  let z : M.Label := ⟨P,l,r⟩
  let slots : Fin d ⊕ Fin t ≃ Fin (t+d) := (Equiv.sumComm _ _).trans finSumFinEquiv
  let σ := slots.toEmbedding.trans ⟨M.word z,M.injective_word z⟩
  have cover : univ.map σ=D := by
    rw [←map_map,map_univ_equiv slots,map_eq_image]
    exact M.word_set z
  refine mem_supports.mpr ⟨σ,cover,?_⟩
  intro e he
  obtain ⟨i,_,rfl⟩:=mem_image.mp he
  rw [cone_facet,map_erase,cover]
  apply (mem_filter.mp (good P _ _)).1
  change M.word z (Fin.natAdd t i)∈M.mark P
  simp [Marking.word,z]

end
end HypergraphJoints.Cone
