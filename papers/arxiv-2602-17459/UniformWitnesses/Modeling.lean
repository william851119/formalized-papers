import UniformWitnesses.Sunflower

namespace UniformWitnesses
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V]

private structure Valid (F : Finset (Finset V)) (W : Finset V → Finset V)
    (B : Finset V) (d s : ℕ) (A : Finset (Finset V)) : Prop where
  small : ∀ D∈A,D.card≤d+1-s
  away : ∀ D∈A,Disjoint D B
  meets : ∀ D∈A,∀ T∈A,(D∩T).Nonempty
  covers : ∀ X∈F,W X=B → ∃ D∈A,D⊆X
  hits : ∀ X∈F,B⊆X → ∀ D∈A,(D∩X).Nonempty

private theorem hit_outside {F : Finset (Finset V)} {B X Y : Finset V}
    (hm : Missing F X B) (hy : Y∈F) (sub : B⊆Y) : ((X\B)∩Y).Nonempty := by
  by_contra! he
  apply hm.2 Y hy
  apply Subset.antisymm _ (subset_inter hm.1 sub)
  intro v hv
  by_contra hb
  have h : v∈(X\B)∩Y := mem_inter.mpr ⟨mem_sdiff.mpr ⟨(mem_inter.mp hv).1,hb⟩,(mem_inter.mp hv).2⟩
  simp [he] at h

private theorem initial_valid {F : Finset (Finset V)} {W : Finset V → Finset V}
    {s d : ℕ} (uniform : Uniform F (d+1)) (wit : ∀ X∈F,Missing F X (W X) ∧ (W X).card=s)
    (B : Finset V) :
    Valid F W B d s ((F.filter (W · = B)).image (·\B)) := by
  have assigned {X} (h : X∈F.filter (W · = B)) :
      X∈F ∧ Missing F X B ∧ B.card=s := by
    obtain ⟨hX,he⟩ := mem_filter.mp h
    exact ⟨hX,he ▸ wit X hX⟩
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro D hD
    obtain ⟨X,hX,rfl⟩ := mem_image.mp hD
    obtain ⟨hx,hm,hs⟩ := assigned hX
    rw [card_sdiff_of_subset hm.1,uniform X hx,hs]
  · intro D hD
    obtain ⟨X,_,rfl⟩ := mem_image.mp hD
    exact disjoint_sdiff_self_left
  · intro D hD T hT
    obtain ⟨X,hX,rfl⟩ := mem_image.mp hD
    obtain ⟨Y,hY,rfl⟩ := mem_image.mp hT
    obtain ⟨_,miss,_⟩ := assigned hX
    obtain ⟨hy,my,_⟩ := assigned hY
    obtain ⟨v,hv⟩ := hit_outside miss hy my.1
    obtain ⟨hd,ht⟩ := mem_inter.mp hv
    exact ⟨v,mem_inter.mpr ⟨hd,mem_sdiff.mpr ⟨ht,(mem_sdiff.mp hd).2⟩⟩⟩
  · intro X hX eq
    exact ⟨X\B,mem_image_of_mem _ (mem_filter.mpr ⟨hX,eq⟩),sdiff_subset⟩
  · intro Y hy sub D hd
    obtain ⟨X,hX,rfl⟩ := mem_image.mp hd
    exact hit_outside (assigned hX).2.1 hy sub

/-- Any set of fewer than r points meeting all r petals must meet the common core. -/
private theorem hits_core {C T : Finset V} {P : Finset (Finset V)}
    (hp : Petals C P) (hcard : T.card<P.card)
    (meet : ∀ D∈P,(D∩T).Nonempty) : (C∩T).Nonempty := by
  by_contra! hc
  have pick (D : ↥P) : ∃ v∈T,v∈D.val\C := by
    obtain ⟨v,hv⟩ := meet _ D.property
    obtain ⟨hd,ht⟩ := mem_inter.mp hv
    refine ⟨v,ht,mem_sdiff.mpr ⟨hd,fun hvC => ?_⟩⟩
    have bad : v∈C∩T := mem_inter.mpr ⟨hvC,ht⟩
    simp [hc] at bad
  let f (D : ↥P) : ↥T := ⟨(pick D).choose,(pick D).choose_spec.1⟩
  apply hcard.not_ge
  apply card_le_card_of_injective (f:=f)
  intro D E eq
  apply Subtype.ext
  by_contra hne
  exact disjoint_left.mp (hp.2 _ D.property _ E.property hne) (pick D).choose_spec.2
    (show (f D).val ∈ E.val\C from eq ▸ (pick E).choose_spec.2)

private theorem replace_valid {F A P : Finset (Finset V)} {W : Finset V → Finset V}
    {B C : Finset V} {d s : ℕ} (uniform : Uniform F (d+1)) (h : Valid F W B d s A)
    (sub : P⊆A) (large : d+2 ≤ P.card) (petals : Petals C P) :
    Valid F W B d s (insert C (A\P)) := by
  obtain ⟨D,hd⟩ := card_pos.mp (show 0<P.card by omega)
  have co := petals.1 D hd
  have hit (T : Finset V) (ht : T∈A) : (C∩T).Nonempty :=
    hits_core petals (by have := h.small T ht; omega) (fun X hx => h.meets X (sub hx) T ht)
  have non : C.Nonempty := (hit D (sub hd)).mono inter_subset_left
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro T ht
    rcases mem_insert.mp ht with rfl|ht
    · exact (card_le_card co).trans (h.small D (sub hd))
    · exact h.small T (mem_sdiff.mp ht).1
  · intro T ht
    rcases mem_insert.mp ht with rfl|ht
    · exact disjoint_of_subset_left co (h.away D (sub hd))
    · exact h.away T (mem_sdiff.mp ht).1
  · intro T ht Z hz
    rcases mem_insert.mp ht with rfl|ht <;> rcases mem_insert.mp hz with eq|hz
    · subst Z; simpa using non
    · exact hit Z (mem_sdiff.mp hz).1
    · subst Z; simpa [inter_comm] using hit T (mem_sdiff.mp ht).1
    · exact h.meets T (mem_sdiff.mp ht).1 Z (mem_sdiff.mp hz).1
  · intro X hX he
    obtain ⟨T,ht,hTX⟩ := h.covers X hX he
    by_cases hp : T∈P
    · exact ⟨C,mem_insert_self ..,(petals.1 T hp).trans hTX⟩
    · exact ⟨T,mem_insert_of_mem (mem_sdiff.mpr ⟨ht,hp⟩),hTX⟩
  · intro X hX hB T ht
    rcases mem_insert.mp ht with rfl|ht
    · exact hits_core petals (by rw [uniform X hX]; omega) (fun Z hz => h.hits X hX hB Z (sub hz))
    · exact h.hits X hX hB T (mem_sdiff.mp ht).1

/-- Lemma 2.2. Compress sunflowers to cores until each uniform layer is small. -/
theorem lemma2_2 {F : Finset (Finset V)} {W : Finset V → Finset V} {d s : ℕ}
    (un : Uniform F (d+1)) (wit : ∀ X∈F,Missing F X (W X) ∧ (W X).card=s) (B : Finset V) :
    Nonempty (Model F W B d s) := by
  classical
  have finish (A : Finset (Finset V)) (h : Valid F W B d s A) : Nonempty (Model F W B d s) := by
    induction A using (measure (fun A : Finset (Finset V) => A.card)).wf.induction with
    | h A ih =>
      by_cases sparse : ∀ C, ∀ P⊆A,Petals C P → P.card<d+2
      · refine ⟨⟨A,h.small,h.away,h.meets,h.covers,h.hits,?_⟩⟩
        have maps : (A : Set (Finset V)).MapsTo card (range (d+2)) :=
          fun D hd => mem_range.mpr (by have := h.small D hd; omega)
        rw [card_eq_sum_card_fiberwise maps]
        apply sum_le_sum
        intro k _
        have cap := sunflower_bound (F:=A.filter (fun D => D.card=k))
          (k:=k) (r:=d+2) (fun D hd => (mem_filter.mp hd).2)
          (fun C P sub => sparse C P (sub.trans (filter_subset _ _)))
        simpa using cap
      · push Not at sparse
        obtain ⟨C,P,sub,petals,large⟩ := sparse
        have lower : (insert C (A\P)).card < A.card := by
          have e := card_insert_le C (A\P)
          rw [card_sdiff_of_subset sub] at e
          have := card_le_card sub
          omega
        exact ih _ lower (replace_valid un h sub large petals)
  exact finish _ (initial_valid un wit B)

theorem system_exists [Nonempty V] {F : Finset (Finset V)} {d s : ℕ}
    (un : Uniform F (d+1)) (hw : UniformWitness F s) :
    ∃ M : System V d s,M.F=F := by
  obtain ⟨W,hW⟩ := hw.select
  let model (B : Finset V) := Classical.choice (lemma2_2 un hW B)
  let center (B : Finset V) := if h : ∃ x,{x}∈(model B).cores then h.choose else Classical.arbitrary V
  refine ⟨⟨F,W,un,hW,model,center,?_⟩,rfl⟩
  intro B h
  simpa [center,h] using h.choose_spec

end
end UniformWitnesses
