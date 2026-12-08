import ColorfulKK.SplitFibers
import ColorfulKK.ClassMixture
import ColorfulKK.EqualityInput

namespace ColorfulKK.Triangle
open CliquePowers CliquePowers.Entropy EntropyTuran.Mixture Finset Real
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ} (G : Graph V r)
variable (ne : Nonempty (Ω G)) {hr : 3≤r} (Z : slack G (Ordered.law ne)=0)

include ne hr Z in
theorem split_live (i : Fin 3) (a : Ω G) (c : Mark r) (hc : c∈marks G i a) : (splitFiber G i a c).Nonempty := by
  let P := Ordered.law ne
  have eq := palette_close G P hr (G.uniform_symmetric ne) i
  rw [show slack G P=0 from Z,mul_zero,zero_div,sqrt_zero] at eq
  have law := (tv_zero_iff ..).mp (le_antisymm eq (tv_nonneg ..))
  have cp : 0<(idealMark G hr i a).mass c := by
    rw [idealMark,uniform_mass,if_pos hc]
    exact inv_pos.mpr (Nat.cast_pos.mpr (card_pos.mpr (marks_nonempty G hr i a)))
  have jp := mul_pos (apex_positive G ne a) cp
  change 0<(joint P (idealMark G hr i)).mass (a,c) at jp
  rw [←law] at jp
  obtain ⟨⟨b,v⟩,eq,pr⟩ := (push_mass_pos_iff ..).mp jp
  have tag : marker G i b v=c := congrArg Prod.snd eq
  have ba : b=a := congrArg Prod.fst eq
  subst b
  exact ⟨v,mem_filter.mpr ⟨(mem_fiber ..).mpr (extension_candidate G P i a v pr),tag⟩⟩

include ne hr Z in
theorem split_part (a : Ω G) (j : SplitCell G a) : splitFiber G j.1 a j.2∈parts G := by
  obtain ⟨v,mem⟩ := split_live G ne Z (hr:=hr) j.1 a j.2 j.2.prop
  obtain ⟨c,hc,cv⟩ := (mem_fiber ..).mp (mem_filter.mp mem).1
  let z := focus G j.1 c
  have zz : focus G j.1 z=c := focus_twice G j.1 c
  have ez : look G j.1 a=coarse j.1 (look G 0 z) := hc.trans (zz ▸ coarse_focus G j.1 z)
  have vx : G.vertex j.1 c=G.vertex 0 z := zz ▸ focus_vertex G j.1 z
  have tag : marker G j.1 a (G.vertex 0 z)=j.2 := by rw [←vx,cv]; exact (mem_filter.mp mem).2
  rw [←tag,splitFiber_eq G j.1 a z ez]
  exact mem_image_of_mem _ (mem_univ _)

include ne hr Z in
theorem split_injective (a : Ω G) : Function.Injective (fun j : SplitCell G a=>splitFiber G j.1 a j.2) := by
  rintro ⟨i,c⟩ ⟨j,d⟩ same
  obtain ⟨v,hv⟩ := split_live G ne Z (hr:=hr) i a c c.prop
  change splitFiber G i a c=splitFiber G j a d at same
  have hw : v∈splitFiber G j a d := same ▸ hv
  have ij := candidate_unique G i j a v ((mem_fiber ..).mp (mem_filter.mp hv).1) ((mem_fiber ..).mp (mem_filter.mp hw).1)
  subst j
  have cd : c=d := Subtype.ext ((mem_filter.mp hv).2.symm.trans (mem_filter.mp hw).2)
  subst d; rfl

include ne hr Z in
/-- For every ordered rainbow triangle the color-refined cells are precisely the
same global partition, up to the labels determined by that triangle. -/
theorem split_family (a : Ω G) :
    univ.image (fun j : SplitCell G a=>splitFiber G j.1 a j.2)=parts G := by
  apply eq_of_subset_of_card_le
  · intro B mem
    obtain ⟨j,_,rfl⟩ := mem_image.mp mem
    exact split_part G ne Z (hr:=hr) a j
  · rw [card_image_of_injective _ (split_injective G ne Z (hr:=hr) a),card_univ,splitCell_card G hr a,
      parts_card G ne (lemma6_1 G (Ordered.law ne) hr (G.uniform_symmetric ne) Z)]

end
end ColorfulKK.Triangle
