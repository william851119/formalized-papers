import SmallVC.Links
import SmallVC.PolynomialRank

namespace SmallVC
open Finset
open scoped Classical
noncomputable section

/-- Apply Frankl–Pach on the actual ground set supporting a family. -/
theorem franklPach_on {α : Type*} [DecidableEq α] {F : Finset (Finset α)}
    (V : Finset α) {d : ℕ} (support : ∀ A ∈ F, A ⊆ V)
    (uniform : Uniform F (d+1)) (missing : ∀ A ∈ F, ∃ B, Missing F A B) :
    F.card ≤ V.card.choose d := by
  let restrict := fun A : Finset α => A.subtype (· ∈ V)
  let G := F.image restrict
  let incl := Function.Embedding.subtype (· ∈ V)
  have undo (A : Finset α) (sub : A ⊆ V) : (restrict A).map incl = A :=
    subtype_map_of_mem (fun _ hx => sub hx)
  have reindex : G.card = F.card := by
    apply card_image_of_injOn
    intro A ha X hx e
    simpa only [undo A (support A ha),undo X (support X hx)] using congrArg (Finset.map incl) e
  have uni : Uniform G (d+1) := by
    intro X hx
    obtain ⟨A,ha,rfl⟩ := mem_image.mp hx
    rw [← card_map (s := restrict A) incl,undo A (support A ha),uniform A ha]
  have hmiss : ∀ X ∈ G, ∃ W, Missing G X W := by
    intro X hx
    obtain ⟨A,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨W,hW⟩ := missing A ha
    refine ⟨restrict W,subtype_mono hW.1,?_⟩
    intro Y hy eq
    obtain ⟨D,hd,rfl⟩ := mem_image.mp hy
    apply hW.2 D hd
    have e := congrArg (Finset.map incl) eq
    simpa only [map_inter,undo A (support A ha),undo D (support D hd),undo W (hW.1.trans (support A ha))] using e
  simpa only [reindex,Fintype.card_coe] using franklPach uni hmiss

/-- Claim 3.3, the Frankl–Pach estimate on the ground set with v removed. -/
theorem claim3_3_card {n d : ℕ} {F : Finset (Finset (Fin n))} {B : Finset (Fin n) → Finset (Fin n)}
    (hd : 0 < d) (uniform : Uniform F (d+1)) (missing : ∀ A ∈ F, Missing F A (B A)) (v : Fin n) :
    (linkX F B v).card ≤ (n-1).choose (d-1) := by
  have sup (A) (ha : A ∈ linkX F B v) : A ⊆ univ.erase v := by
    intro a h
    exact mem_erase.mpr ⟨fun e => linkX_avoids ha (e ▸ h),mem_univ _⟩
  have uni : Uniform (linkX F B v) ((d-1)+1) := by
    rw [Nat.sub_add_cancel hd]
    exact uniform_linkX uniform (fun A ha => (missing A ha).1) v
  simpa only [card_erase_of_mem (mem_univ v),card_univ,Fintype.card_fin] using
    franklPach_on (univ.erase v) sup uni (missing_linkX missing v)

end
end SmallVC
