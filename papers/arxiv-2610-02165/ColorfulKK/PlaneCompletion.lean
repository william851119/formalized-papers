import ColorfulKK.AffinePlane
import ColorfulKK.ProjectiveModel

namespace ColorfulKK.Stability
open Finset
open scoped Classical
noncomputable section
variable {I : Type*} [Fintype I] {r : ℕ} (H : Graph I r)

abbrev LineCode := Option (Σ c : Fin r, ↥(H.lines c))

def extendedLine : LineCode H → Finset (I ⊕ Fin r)
  | none => univ.map Function.Embedding.inr
  | some ⟨c,l⟩ => insert (Sum.inr c) (l.val.map Function.Embedding.inl)

@[simp] theorem affine_on_infinity (x : I) : Sum.inl x ∉ extendedLine H none := by
  simp [extendedLine]

@[simp] theorem ideal_on_infinity (c : Fin r) : Sum.inr c ∈ extendedLine H none := by
  simp [extendedLine]

@[simp] theorem affine_on_line (x : I) (c : Fin r) (l : H.lines c) :
    Sum.inl x ∈ extendedLine H (some ⟨c,l⟩) ↔ x ∈ l.val := by
  simp [extendedLine]

@[simp] theorem ideal_on_line (b c : Fin r) (l : H.lines c) :
    Sum.inr b ∈ extendedLine H (some ⟨c,l⟩) ↔ b=c := by
  simp [extendedLine]

private theorem affine_join (plane : H.PlaneColoring) {x y : I} (xy : x ≠ y) :
    ∃! l : LineCode H, Sum.inl x ∈ extendedLine H l ∧ Sum.inl y ∈ extendedLine H l := by
  obtain ⟨c,⟨l,hl,hx,hy⟩,unique⟩ := plane.join x y xy
  refine ⟨some ⟨c,⟨l,hl⟩⟩,by simpa using And.intro hx hy,?_⟩
  rintro (_|⟨b,m⟩) hit
  · simp at hit
  · simp only [affine_on_line] at hit
    have e := unique b ⟨m.val,m.prop,hit⟩
    subst b
    obtain ⟨n,_,one⟩ := plane.parallel c x
    have e := (one m.val ⟨m.prop,hit.1⟩).trans (one l ⟨hl,hx⟩).symm
    exact congrArg (fun a : H.lines c => (some ⟨c,a⟩ : LineCode H)) (Subtype.ext e)

private theorem mixed_join (plane : H.PlaneColoring) (x : I) (c : Fin r) :
    ∃! l : LineCode H, Sum.inl x ∈ extendedLine H l ∧ Sum.inr c ∈ extendedLine H l := by
  obtain ⟨l,⟨hl,hx⟩,one⟩ := plane.parallel c x
  refine ⟨some ⟨c,⟨l,hl⟩⟩,by simp [hx],?_⟩
  rintro (_|⟨b,m⟩) hit
  · simp at hit
  · simp only [affine_on_line,ideal_on_line] at hit
    obtain ⟨hm,rfl⟩ := hit
    exact congrArg (fun a : H.lines _ => (some ⟨_,a⟩ : LineCode H)) (Subtype.ext (one m.val ⟨m.prop,hm⟩))

private theorem code_join (plane : H.PlaneColoring) {x y : I ⊕ Fin r} (xy : x ≠ y) :
    ∃! l : LineCode H, x ∈ extendedLine H l ∧ y ∈ extendedLine H l := by
  cases x with
  | inl x =>
    cases y with
    | inl y => exact affine_join H plane (fun h => xy (congrArg Sum.inl h))
    | inr y => exact mixed_join H plane x y
  | inr x =>
    cases y with
    | inl y => simpa only [and_comm] using mixed_join H plane y x
    | inr y =>
      refine ⟨none,by simp,?_⟩
      rintro (_|⟨b,m⟩) h
      · rfl
      · obtain ⟨hx,hy⟩ := h
        exact False.elim (xy (congrArg Sum.inr
          (((ideal_on_line H _ _ _).mp hx).trans ((ideal_on_line H _ _ _).mp hy).symm)))

private theorem infinity_meet (c : Fin r) (l : H.lines c) :
    extendedLine H none ∩ extendedLine H (some ⟨c,l⟩) = {Sum.inr c} := by
  ext x
  cases x <;> simp

private theorem code_meet (plane : H.PlaneColoring) {a b : LineCode H} (ab : a ≠ b) :
    (extendedLine H a ∩ extendedLine H b).card = 1 := by
  rcases a with _|⟨c,l⟩ <;> rcases b with _|⟨e,m⟩
  · exact False.elim (ab rfl)
  · rw [infinity_meet,card_singleton]
  · rw [inter_comm,infinity_meet,card_singleton]
  · by_cases eq : c=e
    · subst e
      apply card_eq_one.mpr
      refine ⟨Sum.inr c,?_⟩
      ext z
      cases z with
      | inr x => simp
      | inl x =>
        simp only [mem_inter,affine_on_line,mem_singleton,Sum.inl_ne_inr,iff_false]
        rintro ⟨hl,hm⟩
        obtain ⟨n,_,one⟩ := plane.parallel c x
        have val := (one l.val ⟨l.prop,hl⟩).trans (one m.val ⟨m.prop,hm⟩).symm
        exact ab (congrArg (fun t : H.lines c => (some ⟨c,t⟩ : LineCode H)) (Subtype.ext val))
    · have h := plane.meet c e eq l.val l.prop m.val m.prop
      obtain ⟨x,hx⟩ := card_eq_one.mp h
      apply card_eq_one.mpr
      refine ⟨Sum.inl x,?_⟩
      ext z
      cases z with
      | inl y =>
        have iff := Finset.ext_iff.mp hx y
        simpa using iff
      | inr y =>
        simp only [mem_inter,ideal_on_line,mem_singleton,Sum.inr_ne_inl,iff_false]
        exact fun h => eq (h.1.symm.trans h.2)

/-- Completing the affine plane by one ideal point for each parallel
class and one line containing all ideal points gives a projective plane. -/
def projectiveCompletion (plane : H.PlaneColoring) : ProjectiveIncidence (I ⊕ Fin r) (r-1) where
  order_ge_two := by have := plane.colors; omega
  lines := univ.image (extendedLine H)
  points := by
    rw [Fintype.card_sum,Fintype.card_fin,plane.points]
    have := plane.colors
    omega
  size := by
    intro l hl
    obtain ⟨(_|⟨c,m⟩),_,rfl⟩ := mem_image.mp hl
    · simp [extendedLine]; have := plane.colors; omega
    · rw [extendedLine,card_insert_of_notMem (by simp),card_map,plane.size c m.val m.prop]
  join := by
    intro x y xy
    obtain ⟨l,hl,one⟩ := code_join H plane xy
    refine ⟨extendedLine H l,⟨mem_image_of_mem _ (mem_univ _),hl⟩,?_⟩
    rintro m ⟨hm,hit⟩
    obtain ⟨t,_,rfl⟩ := mem_image.mp hm
    exact congrArg (extendedLine H) (one t hit)
  meet := by
    intro l hl m hm ne
    obtain ⟨a,_,rfl⟩ := mem_image.mp hl
    obtain ⟨b,_,rfl⟩ := mem_image.mp hm
    obtain ⟨x,hx⟩ := card_eq_one.mp (code_meet H plane (fun eq => ne (congrArg (extendedLine H) eq)))
    apply card_eq_one.mpr
    exact ⟨x,Finset.ext (fun p => by simpa only [mem_inter] using Finset.ext_iff.mp hx p)⟩

end
end ColorfulKK.Stability
