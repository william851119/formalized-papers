import BoxDichotomy.IntervalFamily

namespace BoxDichotomy.Intervals.System
open Finset
open scoped Classical
noncomputable section
variable {P : Type*} [Fintype P] {V : P→Type*} [∀i,Fintype (V i)]

private theorem le_number_of_inj (C : System P V) {Y : Type*} [Fintype Y] (f : Y→C.Choice)
    (inj : Function.Injective f) : Fintype.card Y≤C.number := Fintype.card_le_of_injective f inj

omit [∀i,Fintype (V i)] in
/-- A supposed biclique between partial intersections and the last family
produces a complete multipartite subgraph of the original family. -/
theorem partial_free (A : System P V) (l : P) [Nonempty {i : P // i≠l}] {t K : ℕ} (hk : 0<K)
    (free : A.free t)
    (previous : ∀ S : (i : {i : P // i≠l})→Finset (V i.val), (∀i,0<(S i).card) →
      ((A.away l).restrict S).free t → ((A.away l).restrict S).number < K) :
    Avoids (A.adjacent l) K t := by
  classical
  rintro ⟨W,D,wc,dc,adj⟩
  let S (i : {i : P // i≠l}) := W.image fun w=>w.val i
  have nonempty (i) : 0<(S i).card := by
    obtain ⟨w,hw⟩ := card_pos.mp (wc ▸ hk : 0<W.card)
    exact card_pos.mpr ⟨_,mem_image_of_mem _ hw⟩
  let C := (A.away l).restrict S
  let f (w : W) : C.Choice := ⟨fun i=>⟨w.val.val i,mem_image_of_mem _ w.prop⟩,w.val.prop⟩
  have inj : Function.Injective f := by
    intro w v eq
    apply Subtype.ext
    apply Subtype.ext
    funext i
    exact congrArg (fun z : C.Choice=>(z.val i).val) eq
  have many := le_number_of_inj C f inj
  rw [Fintype.card_coe,wc] at many
  have bad : ¬C.free t := fun no=>Nat.not_lt_of_ge many (previous S nonempty no)
  simp only [System.free,not_not] at bad
  obtain ⟨T,tc,clique⟩ := bad
  let q (i : {i : P // i≠l}) := (T i).map (Function.Embedding.subtype _)
  let F := (Equiv.piSplitAt l (fun i=>Finset (V i))).symm (D,q)
  have atLast : F l=D := by simp [F,Equiv.piSplitAt]
  have atOther (i : {i : P // i≠l}) : F i=q i := by simp [F,Equiv.piSplitAt,i.prop]
  apply free
  refine ⟨F,fun i=>?_,fun v member=>?_⟩
  · by_cases h : i=l
    · subst i; exact atLast ▸ dc
    · exact (congrArg card (atOther ⟨i,h⟩)).trans ((card_map _).trans (tc _))
  · have other (i : {i : P // i≠l}) : ∃ z∈T i,z.val=v i := by
      have h := member i.val
      rw [atOther i] at h
      exact mem_map.mp h
    choose u hu eu using other
    have meets := clique u hu
    have common : (A.away l).meets (fun i=>v i.val) := by
      obtain ⟨x,h⟩ := meets
      refine ⟨x,fun i=>?_⟩
      change A.lo i (v i)≤x ∧ x≤A.hi i (v i)
      rw [←eu i]; exact h i
    apply A.extend_common l v common
    intro i
    have hm := (u i).prop
    obtain ⟨w,hw,eq⟩ := mem_image.mp hm
    have inter := (A.adjacent_iff l w (v l)).mp (adj w hw _ (atLast ▸ member l)) i
    simpa only [eq,eu] using inter

theorem g_subsets {I : Type*} [Fintype I] {W : I→Type*} [∀i,Fintype (W i)] (S : ∀i,Finset (W i)) (t : ℕ) :
    g t (fun i=>(S i).card) ≤ g t (fun i=>Fintype.card (W i)) := by
  apply Nat.mul_le_mul_left
  exact sum_le_sum fun i _=>prod_le_prod' fun j _=>card_le_univ (S j)

theorem g_pos {I : Type*} [Fintype I] [Nonempty I] (n : I→ℕ) (pos : ∀i,0<n i) {t : ℕ} (ht : 0<t) :
    0<g t n := by
  apply Nat.mul_pos ht
  apply sum_pos
  · exact fun i _=> Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr (fun j _=>(pos j).ne'))
  · exact univ_nonempty

end
end BoxDichotomy.Intervals.System
