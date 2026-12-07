import UniformWitnesses.Basic

namespace UniformWitnesses.System
open Finset
noncomputable section
variable {V : Type*} [DecidableEq V] {d s : ℕ} (M : System V d s)

theorem member_data {B X : Finset V} (h : X∈M.members B) : X∈M.F ∧ B⊆X := by
  obtain ⟨hX,A,_,sub⟩ := mem_filter.mp h
  exact ⟨hX,subset_union_right.trans sub⟩

theorem image_data {B E : Finset V} (hB : B∈M.B1) (hE : E∈M.images B) :
    E.card=d ∧ B⊆E ∧ M.center B∉E ∧ insert (M.center B) E∈M.F := by
  obtain ⟨X,hX,rfl⟩ := mem_image.mp hE
  obtain ⟨hF,hsub⟩ := M.member_data hX
  have hc := M.center_mem hB hF hsub
  refine ⟨by rw [card_erase_of_mem hc,M.uniform X hF]; omega,?_,notMem_erase _ _,?_⟩
  · intro v hv
    exact mem_erase.mpr ⟨fun eq => M.center_notMem hB (eq ▸ hv), hsub hv⟩
  · rwa [insert_erase hc]

theorem lemma2_4_i {B E X : Finset V} (hB : B∈M.B1) (hE : E∈M.images B)
    (hX : X∈M.F) (sub : E⊆X) : X=insert (M.center B) E := by
  obtain ⟨sz,bs,hnot,_⟩ := M.image_data hB hE
  exact (eq_of_subset_of_card_le (insert_subset (M.center_mem hB hX (bs.trans sub)) sub)
    (by rw [M.uniform X hX,card_insert_of_notMem hnot,sz])).symm

theorem image_parent_unique {E X Y : Finset V} (hE : E∈M.E) (hX : X∈M.F) (hY : Y∈M.F)
    (subX : E⊆X) (subY : E⊆Y) : X=Y := by
  obtain ⟨B,hB,he⟩ := mem_biUnion.mp hE
  exact (M.lemma2_4_i hB he hX subX).trans (M.lemma2_4_i hB he hY subY).symm

theorem lemma2_4_ii {B D : Finset V} (hB : B∈M.B1) (hD : D∈M.B1)
    (hne : M.center B≠M.center D) : Disjoint (M.images B) (M.images D) := by
  apply disjoint_left.mpr
  intro E he hf
  obtain ⟨_,bs,bnot,_⟩ := M.image_data hB he
  obtain ⟨_,_,_,f⟩ := M.image_data hD hf
  have h := M.center_mem hB f (bs.trans (subset_insert _ _))
  exact hne ((mem_insert.mp h).resolve_right bnot)

theorem erase_image_disjoint_forbidden [Fintype V] {B D : Finset V}
    (hB : B∈M.B1) (hD : D∈M.B1) (hne : M.center B≠M.center D) :
    Disjoint (M.forbidden B D) M.E := by
  apply disjoint_left.mpr
  intro E hu he
  obtain ⟨A,hA,ha⟩ := mem_biUnion.mp he
  obtain ⟨_,_,_,hf⟩ := M.image_data hA ha
  obtain ⟨_,sub,hbn,hdn⟩ := mem_filter.mp hu
  have b := M.center_mem hB hf (subset_union_left.trans (sub.trans (subset_insert _ _)))
  have c := M.center_mem hD hf (subset_union_right.trans (sub.trans (subset_insert _ _)))
  exact hne (((mem_insert.mp b).resolve_right hbn).trans ((mem_insert.mp c).resolve_right hdn).symm)

theorem U_disjoint [Fintype V] : Disjoint M.U M.E := by
  apply disjoint_left.mpr
  intro E hU hE
  obtain ⟨⟨B,D⟩,hBD,hu⟩ := mem_biUnion.mp hU
  obtain ⟨hprod,hne,_⟩ := mem_filter.mp hBD
  obtain ⟨hB,hD⟩ := mem_product.mp hprod
  exact disjoint_left.mp (M.erase_image_disjoint_forbidden hB hD hne) hu hE

theorem image_exists {X : Finset V} (hX : X∈M.F1) : ∃ E∈M.E, E⊆X := by
  obtain ⟨B,hB,h⟩ := mem_biUnion.mp hX
  exact ⟨X.erase (M.center B),mem_biUnion.mpr ⟨B,hB,mem_image_of_mem _ h⟩,erase_subset _ _⟩

theorem F1_subset : M.F1⊆M.F := fun _ h => by
  obtain ⟨_,_,hx⟩ := mem_biUnion.mp h
  exact (M.member_data hx).1

theorem F1_card_le_E : M.F1.card≤M.E.card := by
  classical
  let f (X : Finset V) := if h : X∈M.F1 then (M.image_exists h).choose else ∅
  have spec {X} (h : X∈M.F1) : f X∈M.E ∧ f X⊆X := by
    simpa [f,h] using (M.image_exists h).choose_spec
  exact card_le_card_of_injOn f (fun _ h => (spec h).1) (fun _ hx _ hy eq =>
    M.image_parent_unique (spec hx).1 (M.F1_subset hx) (M.F1_subset hy) (spec hx).2
      (eq ▸ (spec hy).2))

theorem corollary2_5 [Fintype V] : M.F1.card+M.U.card≤(Fintype.card V).choose d := by
  calc
    _ ≤ M.E.card+M.U.card := Nat.add_le_add_right M.F1_card_le_E _
    _ = (M.E∪M.U).card := (card_union_of_disjoint M.U_disjoint.symm).symm
    _ ≤ ((univ : Finset V).powersetCard d).card := by
      apply card_le_card
      apply union_subset
      · intro E he
        obtain ⟨B,hB,hE⟩ := mem_biUnion.mp he
        exact mem_powersetCard_univ.mpr (M.image_data hB hE).1
      · intro E he
        obtain ⟨_,_,hu⟩ := mem_biUnion.mp he
        exact (mem_filter.mp hu).1
    _ = _ := by simp

end
end UniformWitnesses.System
