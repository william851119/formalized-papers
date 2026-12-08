import TightJoints.SetTheory.Core
import TightJoints.SetTheory.PartialBound

namespace TightJoints.SetTheory
open KKEntropy KKEntropy.Questions KKEntropy.Joints TightJoints.Structural CliquePowers Finset
open scoped Classical
noncomputable section

/-- The positive-rank equality case of Theorem 1.7, for the paper's
families on the natural numbers. The two equality families use the same
fixed redundant set. -/
theorem theorem1_7_equality {r k m : ℕ} (hk : k<r) {A H : Finset (Finset ℕ)}
    (cert : Certificate r m k A H) {x : ℝ} (hx : ((r-k:ℕ):ℝ)≤x)
    (points : (m:ℝ)=realChoose x (r-k)) (lines : (H.card:ℝ)=realChoose x (r-k-1)) :
    ∃ X Y : Finset ℕ,Disjoint X Y ∧ (X.card:ℝ)=x ∧ Y.card=k ∧
      A=(X.powersetCard (r-k)).image (fun S => S∪Y) ∧
      H=(X.powersetCard (r-k-1)).image (fun S => S∪Y) := by
  let W := A.biUnion id∪H.biUnion id
  let cut (E : Finset ℕ) := univ.filter (fun j : ↥W => j.val∈E)
  let e : ↥W ↪ ℕ := ⟨Subtype.val,Subtype.val_injective⟩
  have project (E : Finset ℕ) (sub : E⊆W) : (cut E).map e=E := by
    ext v
    simp only [cut,mem_map,mem_filter,mem_univ,true_and]
    exact ⟨fun ⟨i,hi,eq⟩ => eq ▸ hi,fun hv => ⟨⟨v,sub hv⟩,hv,rfl⟩⟩
  have sa (D : Finset ℕ) (h : D∈A) : D⊆W := fun x hx =>
    mem_union_left _ (mem_biUnion.mpr ⟨D,h,hx⟩)
  have sh (E : Finset ℕ) (h : E∈H) : E⊆W := fun x hx =>
    mem_union_right _ (mem_biUnion.mpr ⟨E,h,hx⟩)
  have inj {B : Finset (Finset ℕ)} (sub : ∀E∈B,E⊆W) : Set.InjOn cut (B : Set (Finset ℕ)) := by
    intro E hE D hD eq
    rw [←project E (sub E hE),←project D (sub D hD),eq]
  have size (E : Finset ℕ) (sub : E⊆W) : (cut E).card=E.card :=
    (card_map e).symm.trans (congrArg card (project E sub))
  have unA : ∀P∈A.image cut,P.card=k+(r-k) := by
    intro P h
    obtain ⟨D,hD,rfl⟩ := mem_image.mp h
    rw [size D (sa D hD),cert.uniform_top D hD]; omega
  have unH : ∀E∈H.image cut,E.card=k+(r-k)-1 := by
    intro E h
    obtain ⟨S,hs,rfl⟩ := mem_image.mp h
    rw [size S (sh S hs),cert.uniform_shadow S hs]; omega
  have inc : PartialShadow (A.image cut) (H.image cut) (r-k) := by
    intro P h
    obtain ⟨D,hD,rfl⟩ := mem_image.mp h
    apply (cert.available D hD).trans
    apply card_le_card_of_injOn cut
    · intro E he
      obtain ⟨hE,sub⟩ := mem_filter.mp he
      exact mem_filter.mpr ⟨mem_image_of_mem _ hE,fun i hi => mem_filter.mpr ⟨mem_univ _,sub (mem_filter.mp hi).2⟩⟩
    · exact (inj sh).mono (filter_subset ..)
  have hd : 0<r-k := by omega
  obtain ⟨M,good⟩ := partial_marking hd unA unH inc
  have tight : Tight (projectedConfiguration hd M good) x := by
    constructor
    · exact hx
    · simpa only [Fintype.card_coe,card_image_of_injOn (inj sa),cert.top_size] using points
    · simpa only [Fintype.card_coe,card_image_of_injOn (inj sh)] using lines
  obtain ⟨X,Y,dis,xs,ys,top,fac⟩ := equality_finite M hd good tight
  have recover {B : Finset (Finset ℕ)} {s : ℕ} (sub : ∀E∈B,E⊆W)
      (eq : B.image cut=(X.powersetCard s).image (fun S => S∪Y)) :
      B=((X.map e).powersetCard s).image (fun S => S∪Y.map e) := by
    have h₁ : (B.image cut).image (fun S => S.map e)=B := by
      rw [image_image]
      exact image_congr (fun S hS => project S (sub S hS)) |>.trans (image_id (s:=B))
    rw [←h₁,eq,image_image,powersetCard_map,map_eq_image (mapEmbedding e).toEmbedding,image_image]
    apply image_congr
    intro S _
    exact map_union S Y
  exact ⟨X.map e,Y.map e,by simpa using dis,by simpa using xs,by simpa using ys,
    recover sa top,recover sh fac⟩

end
end TightJoints.SetTheory
