import UniformWitnesses.Injection

namespace UniformWitnesses.System
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {d s : ℕ} (M : System V d s)

/-- P′ and U′ from Section 2.3. Membership in pairs already forces the two
centers to be distinct and each center to be outside the other witness. -/
def restrictedPairs (x : V) := M.pairs.filter (fun a => M.center a.1=x ∧ x∉a.2)
def forbiddenAway (x : V) := (M.restrictedPairs x).biUnion fun a => M.forbidden a.1 a.2

private def face (X : Finset V) : Finset V :=
  if h : X∈M.F1 then (M.image_exists h).choose else ∅

omit [Fintype V] in
private theorem face_spec {X : Finset V} (hX : X∈M.F1) : M.face X∈M.E ∧ M.face X⊆X := by
  simpa only [face,dif_pos hX] using (M.image_exists hX).choose_spec

private theorem forbidden_spec {x : V} {T : Finset V} (hT : T∈M.forbiddenAway x) :
    T.card=d ∧ x∉T ∧ insert x T∉M.F ∧ T∉M.E := by
  obtain ⟨⟨B,D⟩,hp,hf⟩ := mem_biUnion.mp hT
  obtain ⟨hp,eq,_⟩ := mem_filter.mp hp
  obtain ⟨hBD,cd,_,_⟩ := mem_filter.mp hp
  obtain ⟨hB,hD⟩ := mem_product.mp hBD
  obtain ⟨hd,sub,bn,dn⟩ := mem_filter.mp hf
  have bsub : B⊆T := subset_union_left.trans sub
  have dsub : D⊆T := subset_union_right.trans sub
  refine ⟨mem_powersetCard_univ.mp hd,eq ▸ bn,?_,?_⟩
  · intro mem
    have hc := M.center_mem hD mem (dsub.trans (subset_insert x T))
    exact (mem_insert.mp hc).elim (fun e => cd (eq.trans e.symm)) dn
  · exact disjoint_left.mp (M.erase_image_disjoint_forbidden hB hD cd) hf

/-- Strengthened Corollary 2.13. Every outside singleton-fiber member uses a
distinct missing star member. Each forbidden face gives a further missing member. -/
theorem restricted_capacity (x : V) :
    (M.F1.filter (x∉·)).card + (M.forbiddenAway x).card ≤ (star x d \ M.F).card := by
  let outside := M.F1.filter (x∉·)
  let faces := outside.image M.face
  have off {X : Finset V} (h : X∈outside) : X∈M.F1 ∧ x∉X := mem_filter.mp h
  have inj : Set.InjOn M.face (outside : Set (Finset V)) := by
    intro X hX Y hY eq
    have a := M.face_spec (off hX).1
    have b := M.face_spec (off hY).1
    exact M.image_parent_unique a.1 (M.F1_subset (off hX).1) (M.F1_subset (off hY).1)
      a.2 (eq.symm ▸ b.2)
  have inE {T : Finset V} (h : T∈faces) : T∈M.E := by
    obtain ⟨X,hX,rfl⟩ := mem_image.mp h
    exact (M.face_spec (off hX).1).1
  have disj : Disjoint faces (M.forbiddenAway x) :=
    disjoint_left.mpr fun _ h f => (M.forbidden_spec f).2.2.2 (inE h)
  have info {T : Finset V} (hT : T∈faces∪M.forbiddenAway x) :
      T.card=d ∧ x∉T ∧ insert x T∉M.F := by
    rcases mem_union.mp hT with h|f
    · obtain ⟨X,hX,rfl⟩ := mem_image.mp h
      obtain ⟨hx,out⟩ := off hX
      obtain ⟨he,sub⟩ := M.face_spec hx
      obtain ⟨B,hB,hE⟩ := mem_biUnion.mp he
      refine ⟨(M.image_data hB hE).1,fun h => out (sub h),?_⟩
      intro hf
      have eq := M.image_parent_unique he (M.F1_subset hx) hf sub (subset_insert ..)
      exact out (eq.symm ▸ mem_insert_self ..)
    · have h := M.forbidden_spec f
      exact ⟨h.1,h.2.1,h.2.2.1⟩
  have sub : (faces∪M.forbiddenAway x).image (insert x) ⊆ star x d \ M.F := by
    intro Y hY
    obtain ⟨T,hT,rfl⟩ := mem_image.mp hY
    obtain ⟨size,fresh,missing⟩ := info hT
    exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨SmallVC.Polynomial.mem_layer.mpr
      (by rw [card_insert_of_notMem fresh,size]),mem_insert_self ..⟩,missing⟩
  have insertInj : Set.InjOn (insert x) (↑(faces∪M.forbiddenAway x) : Set (Finset V)) := by
    intro S hS T hT eq
    simpa [(info hS).2.1,(info hT).2.1] using congrArg (fun A : Finset V => A.erase x) eq
  have h := card_le_card sub
  rw [card_image_of_injOn insertInj,card_union_of_disjoint disj,
    show faces.card=outside.card from card_image_of_injOn inj] at h
  exact h

end
end UniformWitnesses.System
