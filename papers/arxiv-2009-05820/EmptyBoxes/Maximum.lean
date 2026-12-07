import EmptyBoxes.WeightedBox

namespace EmptyBoxes
open Finset Set
open scoped Classical
noncomputable section
variable {d : ℕ}

private theorem exists_empty_box (hd : 0<d) (P : Finset (Point d)) :
    ∃ b : Box d, b.InUnit ∧ b.EmptyOf P := by
  classical
  let j : Fin d := ⟨0,hd⟩
  let V := insert (1:ℝ) ((P.image (fun p => p j)).filter (0<·))
  have non : V.Nonempty := insert_nonempty ..
  let m := V.min' non
  have mp : 0<m := by
    rcases mem_insert.mp (min'_mem V non) with h|h
    · change 0<V.min' non
      rw [h]; norm_num
    · exact (mem_filter.mp h).2
  have one : m≤1 := min'_le _ _ (mem_insert_self ..)
  refine ⟨⟨fun _ => 0,fun _ => m⟩,fun _ => ⟨le_rfl,mp,one⟩,?_⟩
  intro p hp inside
  have mem : p j∈V := mem_insert_of_mem (mem_filter.mpr ⟨mem_image_of_mem _ hp,(inside j).1⟩)
  exact (not_lt_of_ge (min'_le _ _ mem)) (inside j).2

/-- A finite point set has a largest empty open box. Each face can be
extended to a point coordinate or to a boundary face of the cube. -/
theorem dispersion_attained (hd : 0<d) (P : Finset (Point d)) :
    ∃ b : Box d, b.InUnit ∧ b.EmptyOf P ∧ b.vol=dispersion P := by
  classical
  let ends (i : Fin d) := insert (0:ℝ) (insert 1 (P.image (fun x => x i)))
  let C := (i : Fin d) → ↥(ends i)
  let box (w : C×C) : Box d := ⟨fun i => (w.1 i).val,fun i => (w.2 i).val⟩
  let s := univ.filter (fun w => (box w).InUnit ∧ (box w).EmptyOf P)
  have extend (b : Box d) (h : b.InUnit) (empty : b.EmptyOf P) :
      ∃ w∈s, b.vol≤(box w).vol := by
    let l i := (ends i).filter (·≤b.lo i)
    let r i := (ends i).filter (b.hi i≤·)
    have zero (i : Fin d) : 0∈l i := mem_filter.mpr ⟨mem_insert_self ..,(h i).1⟩
    have one (i : Fin d) : 1∈r i := mem_filter.mpr ⟨mem_insert_of_mem (mem_insert_self ..),(h i).2.2⟩
    let u (i : Fin d) := (l i).max' ⟨0,zero i⟩
    let v (i : Fin d) := (r i).min' ⟨1,one i⟩
    have lu i : u i∈l i := max'_mem ..
    have rv i : v i∈r i := min'_mem ..
    let w : C×C := ⟨fun i => ⟨u i,(mem_filter.mp (lu i)).1⟩,
      fun i => ⟨v i,(mem_filter.mp (rv i)).1⟩⟩
    have left i : u i≤b.lo i := (mem_filter.mp (lu i)).2
    have right i : b.hi i≤v i := (mem_filter.mp (rv i)).2
    refine ⟨w,mem_filter.mpr ⟨mem_univ _,?_,?_⟩,?_⟩
    · exact fun i => ⟨le_max' _ _ (zero i),(left i).trans_lt ((h i).2.1.trans_le (right i)),min'_le _ _ (one i)⟩
    · intro p hp inside
      apply empty p hp
      intro i
      have pe : p i∈ends i := mem_insert_of_mem (mem_insert_of_mem (mem_image_of_mem _ hp))
      have bi := inside i
      change u i < p i ∧ p i < v i at bi
      constructor
      · by_contra! fail
        exact bi.1.not_ge (le_max' _ _ (mem_filter.mpr ⟨pe,fail⟩ : p i∈l i))
      · by_contra! fail
        exact bi.2.not_ge (min'_le _ _ (mem_filter.mpr ⟨pe,fail⟩ : p i∈r i))
    · exact prod_le_prod (fun i _ => (sub_pos.mpr (h i).2.1).le)
        (fun i _ => sub_le_sub (right i) (left i))
  obtain ⟨b,bh,be⟩ := exists_empty_box hd P
  obtain ⟨w,hw,_⟩ := extend b bh be
  obtain ⟨m,hm,big⟩ := s.exists_max_image (fun z => (box z).vol) ⟨w,hw⟩
  obtain ⟨unit,empty⟩ := (mem_filter.mp hm).2
  refine ⟨box m,unit,empty,(volume_le_dispersion unit empty).antisymm ?_⟩
  apply dispersion_le (box m |>.volume_pos unit).le
  intro a au ae
  obtain ⟨z,hz,le⟩ := extend a au ae
  exact le.trans (big z hz)

/-- The infimum definition agrees with the universal empty-box
formulation in the first paragraph of the paper. -/
theorem le_minDispersion_iff {d n : ℕ} (hd : 0<d) {a : ℝ} :
    a≤minDispersion d n ↔ ∀ P : Finset (Point d), P.card=n → (∀ p∈P,inCube p) →
      ∃ b : Box d, b.InUnit ∧ b.EmptyOf P ∧ a≤b.vol := by
  constructor
  · intro h P card unit
    obtain ⟨b,bu,be,e⟩ := dispersion_attained hd P
    exact ⟨b,bu,be,e ▸ h.trans (minDispersion_le_set P card unit)⟩
  · intro h
    apply le_minDispersion hd
    intro P sz unit
    obtain ⟨b,bu,be,lower⟩ := h P sz unit
    exact lower.trans (volume_le_dispersion bu be)

end
end EmptyBoxes
