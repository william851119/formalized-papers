import Spread.AffineCoordinates
import Spread.NormalizedBound

/-! Transport of the marked point sets of Theorem 4.1 into the affine chart. -/

namespace Spread
open Finset Kakeya
open scoped Classical
noncomputable section
variable {F ι : Type*} [Field F] [Fintype ι] {s q : ℕ}

def Plane.markedParameters (H : Plane F s) (P : Finset (Fin (s+1) → F)) : Finset F :=
  P.image (fun x => H.flatten x 0)

private theorem Plane.flatten_on_line (H : Plane F s) (l : Line F (s+1)) (ht : H.transverse l)
    (x : Fin (s+1) → F) (onLine : ∃ t, l.atParam t=x) :
    H.flatten x=linePoint (Fin.cons 0 (H.sectionPoint l)) (Fin.cons 1 (H.normalizedSlope l)) (H.flatten x 0) := by
  obtain ⟨t,rfl⟩ := onLine
  have eq := H.flatten_line l ht t
  have first := congrFun eq 0
  simp only [linePoint,Fin.cons_zero,mul_one,zero_add] at first
  rw [first]
  exact eq

theorem Plane.card_markedParameters (H : Plane F s) (l : Line F (s+1)) (ht : H.transverse l)
    (P : Finset (Fin (s+1) → F)) (onLine : ∀ x ∈ P, ∃ t, l.atParam t=x) :
    (H.markedParameters P).card=P.card := by
  apply card_image_of_injOn
  intro x hx y hy eq
  apply H.flatten.injective
  rw [H.flatten_on_line l ht x (onLine x hx),H.flatten_on_line l ht y (onLine y hy)]
  rw [show H.flatten x 0=H.flatten y 0 from eq]

theorem Plane.markedParameters_avoid_zero (H : Plane F s) (P : Finset (Fin (s+1) → F))
    (away : ∀ x ∈ P, x ∉ H.carrier) : 0 ∉ H.markedParameters P := by
  rintro h
  obtain ⟨x,hx,eq⟩ := mem_image.mp h
  exact away x hx ((H.flatten_plane_iff x).mp eq)

theorem Plane.marked_union_image (H : Plane F s) (L : ι → Line F (s+1)) (ht : ∀ i, H.transverse (L i))
    (P : ι → Finset (Fin (s+1) → F)) (onLine : ∀ i x, x ∈ P i → ∃ t, (L i).atParam t=x) :
    (univ.biUnion (fun i => (H.markedParameters (P i)).image (linePoint (Fin.cons 0 (H.sectionPoint (L i)))
        (Fin.cons 1 (H.normalizedSlope (L i)))))) = (univ.biUnion P).image H.flatten := by
  ext z
  constructor
  · intro hz
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hz
    obtain ⟨t,ht',rfl⟩ := mem_image.mp hi
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ht'
    exact mem_image.mpr ⟨x,mem_biUnion.mpr ⟨i, mem_univ _,hx⟩,H.flatten_on_line _ (ht i) _ (onLine i x hx)⟩
  · intro hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hx
    exact mem_biUnion.mpr ⟨i,mem_univ _,mem_image.mpr ⟨H.flatten x 0,mem_image.mpr ⟨x,hi,rfl⟩,
      (H.flatten_on_line _ (ht i) _ (onLine i x hi)).symm⟩⟩

private theorem section_card_dimension_one (H : Plane F 0) (L : ι → Line F 1) (sectionOK : SpreadSection L H) :
    Fintype.card ι ≤ 1 := by
  have h := Fintype.card_le_of_injective (fun i => H.sectionPoint (L i)) sectionOK.2.1
  simpa using h

/-- Theorem 4.1, with a dimension-only constant and a separate one-dimensional case. -/
theorem theorem_four_one (hq : 2≤q)
    (H : Plane F s) (L : ι → Line F (s+1)) (sectionOK : SpreadSection L H)
    (P : ι → Finset (Fin (s+1) → F)) (onLine : ∀ i x, x ∈ P i → ∃ t, (L i).atParam t=x)
    (size : ∀ i, (P i).card=q-1) (away : ∀ i x, x ∈ P i → x ∉ H.carrier)
    (room : (univ.biUnion P).card+Fintype.card ι ≤ q^(s+1)) :
    (Fintype.card ι:ℝ) ≤ (2*((s+1:ℕ):ℝ))*(q:ℝ)^(((s+1:ℕ):ℝ)-1/((s+1:ℕ):ℝ)) := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · norm_num
    exact (section_card_dimension_one H L sectionOK).trans (by decide)
  · apply normalized_size_bound hs hq (fun i => H.sectionPoint (L i)) (fun i => H.normalizedSlope (L i))
      sectionOK.2.1 sectionOK.2.2 (fun i => H.markedParameters (P i))
    · exact fun i => (H.card_markedParameters (L i) (sectionOK.1 i) (P i) (onLine i)).trans (size i)
    · exact fun i => H.markedParameters_avoid_zero _ (away i)
    · rw [markedPoints,H.marked_union_image L sectionOK.1 P onLine,card_image_of_injective _ H.flatten.injective]
      exact room

end
end Spread
