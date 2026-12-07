import RedBlue.Window
import RedBlue.Sweep

namespace RedBlue.AngularWindow
open Finset
open scoped Classical
noncomputable section

variable {S : Finset Point} {c : Point} (W : AngularWindow S c)

def angles (E : Finset Point) : Finset ℝ := (W.rays ∩ E).image W.angle

theorem angles_card (E : Finset Point) : (W.angles E).card = (W.rays ∩ E).card :=
  card_image_of_injOn (W.inj.mono (by intro x hx; exact (Finset.mem_inter.mp hx).1))

theorem angles_sub {E : Finset Point} : W.angles E ⊆ W.rays.image W.angle :=
  image_subset_image inter_subset_left

theorem angles_disjoint {R B : Finset Point} (dis : Disjoint R B) :
    Disjoint (W.angles R) (W.angles B) := by
  apply Finset.disjoint_left.mpr
  intro y hr hb
  obtain ⟨r,rin,rfl⟩ := mem_image.mp hr
  obtain ⟨b,bin,eq⟩ := mem_image.mp hb
  obtain ⟨wr,rr⟩ := Finset.mem_inter.mp rin
  obtain ⟨wb,bb⟩ := Finset.mem_inter.mp bin
  exact Finset.disjoint_left.mp dis rr ((W.inj wb wr eq) ▸ bb)

theorem reverse_angles (E : Finset Point) :
    W.reverse.angles E = (W.angles E).image (fun z => -z) := by
  simp only [angles, image_image]
  rfl

private def selected (E : Finset Point) (e : ℝ × ℝ) :=
  (W.rays ∩ E).filter (fun x => e.1 ≤ W.angle x ∧ W.angle x ≤ e.2)

private theorem selected_card (E : Finset Point) (e : ℝ × ℝ) :
    (W.selected E e).card = (Sweep.slice (W.angles E) e).card := by
  have image : (W.selected E e).image W.angle = Sweep.slice (W.angles E) e := by
    ext z
    simp only [selected,angles,Sweep.mem_slice,mem_image,mem_filter]
    constructor
    · rintro ⟨x,⟨hx,bounds⟩,rfl⟩
      exact ⟨⟨x,hx,rfl⟩,bounds⟩
    · rintro ⟨⟨x,hx,rfl⟩,bounds⟩
      exact ⟨x,⟨hx,bounds⟩,rfl⟩
  rw [←image]
  exact (card_image_of_injOn (W.inj.mono (fun x hx => (Finset.mem_inter.mp (mem_filter.mp hx).1).1))).symm

theorem sector_card {E : Finset Point} (sub : E⊆S) (e : ℝ × ℝ)
    (left : e.1 ∈ W.rays.image W.angle) (right : e.2 ∈ W.rays.image W.angle) (lt : e.1<e.2) :
    (inRegion E (W.sector e.1 e.2)).card =
      (Sweep.slice (W.angles E) e).card + (if c∈E then 1 else 0) := by
  let A := W.selected E e
  have no : c∉A := fun h => (mem_erase.mp (W.sub (Finset.mem_inter.mp (mem_filter.mp h).1).1)).1 rfl
  have mem (x : Point) : x∈inRegion E (W.sector e.1 e.2) ↔ (x=c ∧ c∈E) ∨ x∈A := by
    simp only [inRegion, A, selected, mem_filter, Finset.mem_inter]
    constructor
    · rintro ⟨xe,xs⟩
      rcases (W.trace _ left _ right lt x (sub xe)).mp xs with eq|⟨xr,lo,hi⟩
      · exact Or.inl ⟨eq,eq ▸ xe⟩
      · exact Or.inr ⟨⟨xr,xe⟩,lo,hi⟩
    · rintro (⟨rfl,xe⟩|⟨⟨xr,xe⟩,lo,hi⟩)
      · exact ⟨xe,(W.trace _ left _ right lt x (sub xe)).mpr (Or.inl rfl)⟩
      · exact ⟨xe,(W.trace _ left _ right lt x (sub xe)).mpr (Or.inr ⟨xr,lo,hi⟩)⟩
  rw [← W.selected_card E e]
  by_cases hc : c∈E
  · have eq : inRegion E (W.sector e.1 e.2) = insert c A := by
      ext x
      simp only [mem, hc, and_true, mem_insert]
    rw [eq,card_insert_of_notMem no,if_pos hc]
  · have eq : inRegion E (W.sector e.1 e.2) = A := by
      ext x
      simp only [mem,hc,and_false,false_or]
    simp [eq,hc,A]

end
end RedBlue.AngularWindow
