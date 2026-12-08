import TightJoints.PermutationPacking
import TightJoints.SetTheory.Systems
import TightJoints.PackingMultiplicity

namespace TightJoints.Extremizer
open Finset SetTheory
open scoped Classical
noncomputable section
variable {r : ℕ} (k m : Fin r→ℕ)
abbrev Position := (a : Slot m) × Fin (k a.1)

theorem position_card : Fintype.card (Position k m)=dimension k m := by
  simp [Position,Slot,dimension,Fintype.card_sigma,Fintype.sum_sigma,Nat.mul_comm]

private def inBlock (a : Slot m) : Fin (k a.1) ↪ Position k m :=
  ⟨fun j => ⟨a,j⟩,fun _ _ eq => by simpa using eq⟩

def positions (a : Slot m) := univ.map (inBlock k m a)

@[simp] theorem positions_card (a : Slot m) : (positions k m a).card=k a.1 := by
  simp [positions]

@[simp] theorem mem_positions (a : Slot m) (j : Fin (k a.1)) :
    (⟨a,j⟩ : Position k m)∈positions k m a :=
  mem_map_of_mem (inBlock k m a) (mem_univ j)

variable {V : Type*} [Fintype V]
abbrev Faces (V : Type*) [Fintype V] (n : ℕ) := ↥((univ : Finset V).powersetCard n)
abbrev Copies (a : Slot m) :=
  Faces V (dimension k m-k a.1) × Fin ((k a.1).factorial*(dimension k m-k a.1).factorial)
abbrev Label := (a : Slot m) × Copies (V:=V) k m a

/-- Different slot numbers distinguish copies within each color. For a fixed
slot, the complementary hyperplanes and the copy number determine the order. -/
def labelAt (T : Finset V) (σ : Position k m ≃ ↥T) (a : Slot m) : Label (V:=V) k m := by
  let p := imageCopy (positions k m a) σ
  let E := p.1ᶜ.map (Function.Embedding.subtype (·∈T))
  have size : T.card=dimension k m := by
    simpa using (Fintype.card_congr σ).symm.trans (position_card k m)
  have cardE : E.card=dimension k m-k a.1 := by
    simp only [E,p,card_map,card_compl,imageCopy_fst,Fintype.card_coe,size,positions_card]
  exact ⟨a,⟨E,mem_powersetCard.mpr ⟨subset_univ _,cardE⟩⟩,
    Fin.cast (by rw [positions_card,position_card]) p.2⟩

@[simp] theorem labelAt_slot (T : Finset V) (σ : Position k m ≃ ↥T) (a : Slot m) :
    (labelAt k m T σ a).1=a := rfl

theorem labelAt_injective (T : Finset V) (a : Slot m) :
    Function.Injective (fun σ => labelAt k m T σ a) := by
  intro σ τ eq
  apply imageCopy_injective (positions k m a)
  apply Prod.ext
  · apply compl_injective
    apply Finset.map_injective (Function.Embedding.subtype (·∈T))
    exact congrArg (fun l : Label (V:=V) k m => l.2.1.val) eq
  · apply Fin.ext
    exact congrArg (fun l : Label (V:=V) k m => l.2.2.val) eq

def edge (T : Finset V) (σ : Position k m ≃ ↥T) := univ.image (labelAt k m T σ)

theorem edges_disjoint (T : Finset V) {σ τ : Position k m ≃ ↥T} (ne : σ≠τ) :
    Disjoint (edge k m T σ) (edge k m T τ) := by
  apply disjoint_left.mpr
  intro l hs ht
  obtain ⟨a,_,rfl⟩ := mem_image.mp hs
  obtain ⟨b,_,eq⟩ := mem_image.mp ht
  obtain rfl : b=a := congrArg Sigma.fst eq
  exact ne ((labelAt_injective k m T b eq).symm)

theorem factorial_le_packing (T : Finset V) (size : T.card=dimension k m)
    [Nonempty (Slot m)] (G : Finset (Finset (Label (V:=V) k m)))
    (joint : ∀ σ,edge k m T σ∈G) : (dimension k m).factorial≤Multiplicity.packingNumber G := by
  let f (σ : Position k m ≃ ↥T) : G := ⟨edge k m T σ,joint σ⟩
  have inj : Function.Injective f := by
    intro σ τ eq
    by_contra ne
    have a := Classical.arbitrary (Slot m)
    have h := mem_image_of_mem (labelAt k m T σ) (mem_univ a)
    have ht : edge k m T σ=edge k m T τ := congrArg Subtype.val eq
    exact disjoint_left.mp (edges_disjoint k m T ne) h (ht ▸ h)
  let P := univ.image f
  have packing : P∈Multiplicity.packings G := by
    simp only [Multiplicity.packings,mem_filter,mem_univ,true_and]
    intro e he g hg ne
    obtain ⟨σ,_,rfl⟩ := mem_image.mp he
    obtain ⟨τ,_,rfl⟩ := mem_image.mp hg
    exact edges_disjoint k m T (fun same => ne (congrArg f same))
  have equiv : Position k m ≃ ↥T := Fintype.equivOfCardEq
    (by rw [position_card,Fintype.card_coe,size])
  have count : P.card=(dimension k m).factorial := by
    rw [show P=univ.image f from rfl,card_image_of_injective _ inj,card_univ,
      Fintype.card_equiv equiv,position_card]
  exact count ▸ (le_sup (f:=card) packing)

end
end TightJoints.Extremizer
