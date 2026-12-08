import HypergraphJoints.ConeCopies
import HypergraphJoints.ConeCover
import Mathlib.Order.Lattice.Nat

namespace HypergraphJoints.Cone
open Finset
open scoped Classical
noncomputable section
variable {d : ℕ} {H : Finset (Finset (Fin d))} {V : Type} [Fintype V]

/-- Each supporting set is the union of some of the host edges. Consequently
the maximum exists even if the number of isolated host vertices is unbounded. -/
theorem supports_card_le_powerset (noiso : NoIsolates H) (hd : 0<d) (t : ℕ)
    (G : Finset (Finset V)) : (supports H t G).card≤2^G.card := by
  have sub : supports H t G⊆G.powerset.image (fun S=>S.biUnion id) := by
    intro D hD
    obtain ⟨σ,eq,inc⟩:=mem_supports.mp hD
    let S := G.filter (fun E=>E⊆D)
    refine mem_image.mpr ⟨S,mem_powerset.mpr (filter_subset _ _),?_⟩
    apply Subset.antisymm
    · exact biUnion_subset.mpr (fun E hE=> (mem_filter.mp hE).2)
    · intro v hv
      rw [←eq] at hv
      obtain ⟨i,_,rfl⟩:=mem_map.mp hv
      have hasEdge : ∃e∈H,i∈coneEdge t e := by
        cases i with
        | inl i =>
          obtain ⟨e,he,ie⟩:=noiso i
          exact ⟨e,he,by simpa [coneEdge] using ie⟩
        | inr i =>
          obtain ⟨e,he,_⟩:=noiso ⟨0,hd⟩
          exact ⟨e,he,by simp [coneEdge]⟩
      obtain ⟨e,he,ie⟩:=hasEdge
      exact mem_biUnion.mpr ⟨_,mem_filter.mpr ⟨inc e he,eq ▸ map_subset_map.mpr (subset_univ _)⟩,
        mem_map_of_mem _ ie⟩
  exact (card_le_card sub).trans (card_image_le.trans_eq (card_powerset G))

def attainable (H : Finset (Finset (Fin d))) (t n : ℕ) : Set ℕ :=
  {j | ∃ (V : Type) (inst : Fintype V) (G : Finset (Finset V)),
    G.card=n ∧ (@supports d V inst H t G).card=j}

/-- Definition 1.3 for the $t$-cone of $H$, with exactly $n$ host edges. -/
def maximum (H : Finset (Finset (Fin d))) (t n : ℕ) : ℕ := sSup (attainable H t n)

theorem maximum_spec (noiso : NoIsolates H) (hd : 0<d) (t n : ℕ) :
    IsGreatest (attainable H t n) (maximum H t n) := by
  have inhabited : (attainable H t n).Nonempty := by
    let G : Finset (Finset (Fin n)) := univ.image singleton
    have size : G.card=n := by rw [card_image_of_injective _ singleton_injective,card_univ,Fintype.card_fin]
    exact ⟨_,Fin n,inferInstance,G,size,rfl⟩
  have bounded : BddAbove (attainable H t n) := by
    refine ⟨2^n,?_⟩
    rintro _ ⟨V,inst,G,size,rfl⟩
    letI := inst
    simpa only [←size] using supports_card_le_powerset noiso hd t G
  exact ⟨Nat.sSup_mem inhabited bounded,fun _ h=>le_csSup bounded h⟩

theorem le_maximum (noiso : NoIsolates H) (hd : 0<d) (t : ℕ) (G : Finset (Finset V)) :
    (supports H t G).card ≤ maximum H t G.card :=
  (maximum_spec noiso hd t G.card).2 ⟨V,inferInstance,G,rfl,rfl⟩

end
end HypergraphJoints.Cone
