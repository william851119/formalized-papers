import RedBlue.RadialCycle
import RedBlue.WindowCounts

namespace RedBlue
open Finset Set Real ConvexHoles
open scoped Classical
noncomputable section

private theorem cover_occupied {R B : Finset Point} {c : Point} (P : RadialPath (R∪B) c)
    (W : AngularWindow (R∪B) c) (dis : Disjoint R B) (reverse : Bool)
    (covered : Sweep.Cover (W.angles R) (W.angles B))
    (between : ∀ x∈W.rays, ∀ y∈W.rays, W.angle x < W.angle y → ∀ z∈(R∪B).erase c,
      circularBetween (rawAngle c (if reverse then y else x)) (rawAngle c z)
        (rawAngle c (if reverse then x else y)) →
      z∈W.rays ∧ W.angle x < W.angle z ∧ W.angle z < W.angle y) :
    covered.blocks.card ≤ (P.occupied (if reverse then B else R) (if reverse then R else B)).card := by
  have pick (e : ℝ×ℝ) (he : e∈covered.blocks) :
      ∃ j∈P.occupied (if reverse then B else R) (if reverse then R else B),
        e.1 ≤ W.angle (P.point j) ∧ W.angle (P.point j) ≤ e.2 := by
    obtain ⟨a,ha,b,hb,ab,gap⟩ := (covered.good e he).adjacent (W.angles_disjoint dis)
    obtain ⟨ar,al,ah⟩ := Sweep.mem_slice.mp ha
    obtain ⟨bb,bl,bh⟩ := Sweep.mem_slice.mp hb
    obtain ⟨x,xr,rfl⟩ := mem_image.mp ar
    obtain ⟨y,yb,rfl⟩ := mem_image.mp bb
    obtain ⟨xw,red⟩ := Finset.mem_inter.mp xr
    obtain ⟨yw,blue⟩ := Finset.mem_inter.mp yb
    have none (z : Point) (hz : z∈(R∪B).erase c) :
        ¬circularBetween (rawAngle c (if reverse then y else x)) (rawAngle c z)
          (rawAngle c (if reverse then x else y)) := by
      intro inside
      obtain ⟨zw,xz,zy⟩ := between x xw y yw ab z hz inside
      apply gap (W.angle z) _ ⟨xz,zy⟩
      rcases mem_union.mp (mem_erase.mp hz).2 with red|blue
      · exact mem_union_left _ (mem_image_of_mem _ (Finset.mem_inter.mpr ⟨zw,red⟩))
      · exact mem_union_right _ (mem_image_of_mem _ (Finset.mem_inter.mpr ⟨zw,blue⟩))
    have xy : x≠y := fun q => Finset.disjoint_left.mp dis red (q ▸ blue)
    cases reverse with
    | false =>
      obtain ⟨j,jh,q,pr⟩ := P.predecessor_of_gap (W.sub xw) (W.sub yw) xy none
      exact ⟨j,mem_filter.mpr ⟨jh,q ▸ blue,pr ▸ red⟩,q ▸ bl,q ▸ bh⟩
    | true =>
      obtain ⟨j,jh,q,pr⟩ := P.predecessor_of_gap (W.sub yw) (W.sub xw) xy.symm none
      exact ⟨j,mem_filter.mpr ⟨jh,q ▸ red,pr ▸ blue⟩,q ▸ al,q ▸ ah⟩
  let label (e : ℝ×ℝ) := if h : e∈covered.blocks then (pick e h).choose else 0
  have labels (e) (h : e∈covered.blocks) :
      label e ∈ P.occupied (if reverse then B else R) (if reverse then R else B) ∧
      e.1 ≤ W.angle (P.point (label e)) ∧ W.angle (P.point (label e)) ≤ e.2 := by
    simpa [label,h] using (pick e h).choose_spec
  apply card_le_card_of_injOn label (fun i hi => (labels i hi).1)
  intro e he f hf eq
  by_contra ne
  have a := (labels e he).2
  have b := (labels f hf).2
  rw [eq] at a
  rcases covered.apart e he f hf ne with l|r <;> linarith [a.1,a.2,b.1,b.2]

private theorem cut_between {S : Finset Point} {c : Point} (gp : GeneralPosition S) (hc : c∈S)
    {t : ℝ} (tl : -π≤t) (th : t≤π)
    {x y z : Point} (hx : x∈(windowOfCut S c gp hc t tl th).rays)
    (xy : cutAngle t c x < cutAngle t c y)
    (hz : z∈S.erase c) (inside : circularBetween (rawAngle c x) (rawAngle c z) (rawAngle c y)) :
    z∈(windowOfCut S c gp hc t tl th).rays ∧ cutAngle t c x < cutAngle t c z ∧
      cutAngle t c z < cutAngle t c y := by
  have arc := (circularBetween_cut t c x z y).mpr inside
  obtain between|⟨_,no⟩|⟨no,_⟩ := arc
  · exact ⟨mem_filter.mpr ⟨hz,(mem_filter.mp hx).2.trans between.1.le⟩,between⟩
  · exact False.elim (xy.asymm no)
  · exact False.elim (xy.asymm no)

/-- Equation (1) for the sweep starting at the first boundary ray. -/
theorem forward_blocks_le {R B : Finset Point} {c : Point} (gp : GeneralPosition (R∪B))
    (dis : Disjoint R B) (hr : c∈R) {t : ℝ} (tl : -π≤t) (th : t≤π)
    (C : Sweep.Cover ((windowOfCut (R∪B) c gp (mem_union_left B hr) t tl th).angles R)
      ((windowOfCut (R∪B) c gp (mem_union_left B hr) t tl th).angles B)) :
    C.blocks.card ≤ blueSectorCount gp c hr := by
  let W := windowOfCut (R∪B) c gp (mem_union_left B hr) t tl th
  let P := (exists_radial_path gp (mem_union_left B hr)).some
  apply cover_occupied P W dis false C
  intro x hx y _ xy z hz inside
  exact cut_between gp (mem_union_left B hr) tl th hx xy hz inside

/-- Equation (1) when the two boundary rays of the half-plane are reversed. -/
theorem reverse_blocks_le {R B : Finset Point} {c : Point} (gp : GeneralPosition (R∪B))
    (dis : Disjoint R B) (hr : c∈R) {t : ℝ} (tl : -π≤t) (th : t≤π)
    (C : Sweep.Cover ((windowOfCut (R∪B) c gp (mem_union_left B hr) t tl th).reverse.angles R)
      ((windowOfCut (R∪B) c gp (mem_union_left B hr) t tl th).reverse.angles B)) :
    C.blocks.card ≤ blueSectorCount gp c hr := by
  let W := windowOfCut (R∪B) c gp (mem_union_left B hr) t tl th
  let P := (exists_radial_path gp (mem_union_left B hr)).some
  change C.blocks.card ≤ (P.occupied R B).card
  rw [P.occupied_swap dis]
  apply cover_occupied P W.reverse dis true C
  intro x _ y hy xy z hz inside
  change -cutAngle t c x < -cutAngle t c y at xy
  obtain ⟨zw,yz,zx⟩ := cut_between gp (mem_union_left B hr) tl th hy (neg_lt_neg_iff.mp xy) hz inside
  exact ⟨zw,neg_lt_neg zx,neg_lt_neg yz⟩

end
end RedBlue
