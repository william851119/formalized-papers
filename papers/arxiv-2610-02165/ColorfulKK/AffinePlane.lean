import ColorfulKK.PlaneCounts

namespace ColorfulKK.Graph
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] {r : ℕ} (G : Graph V r)

/-- The color classes, with incidence given by membership in their lines,
form an affine plane of order r−1. -/
structure PlaneColoring : Prop where
  colors : 3≤r
  points : Fintype.card V=(r-1)^2
  complete : G.Complete
  size : ∀c,∀l∈G.lines c,l.card=r-1
  classes : ∀c,(G.lines c).card=r-1
  parallel : ∀c x,∃! l,l∈G.lines c ∧ x∈l
  meet : ∀c d,c≠d→∀l∈G.lines c,∀m∈G.lines d,(l∩m).card=1
  join : ∀x y,x≠y→∃! c,∃l∈G.lines c,x∈l ∧ y∈l

private theorem line_through (h : G.PlaneCounts) {l : Finset V} {c : Fin r} (hl : l∈G.lines c)
    {x : V} (hx : x∈l) : G.line x c=l := by
  obtain ⟨y,_,rfl⟩ := mem_image.mp hl
  exact G.line_eq_of_mem h hx

theorem line_intersection_le (h : G.PlaneCounts) {c d : Fin r} (diff : c≠d) {l m : Finset V}
    (hl : l∈G.lines c) (hm : m∈G.lines d) : (l∩m).card≤1 := by
  apply card_le_one.mpr
  intro x hx y hy
  by_contra! ne
  obtain ⟨xl,xm⟩ := mem_inter.mp hx
  obtain ⟨yl,ym⟩ := mem_inter.mp hy
  rw [←G.line_through h hl xl] at yl
  rw [←G.line_through h hm xm] at ym
  exact diff (Option.some.inj (((G.mem_line.mp yl).resolve_left ne.symm).symm.trans
    ((G.mem_line.mp ym).resolve_left ne.symm)))

theorem class_size (h : G.PlaneCounts) (c : Fin r) : (G.lines c).card=r-1 := by
  have partition : (G.lines c).biUnion id=univ := by
    apply eq_univ_of_forall
    intro x
    exact mem_biUnion.mpr ⟨G.line x c,mem_image_of_mem _ (mem_univ x),G.mem_line.mpr (Or.inl rfl)⟩
  have dis : ((G.lines c : Finset (Finset V)) : Set (Finset V)).PairwiseDisjoint id := by
    intro l hl m hm diff
    exact disjoint_left.mpr (fun x xl xm=>diff ((G.line_through h hl xl).symm.trans (G.line_through h hm xm)))
  have count := congrArg card partition
  rw [card_biUnion dis,card_univ,h.points] at count
  have num : ∑l∈G.lines c,l.card=(G.lines c).card*(r-1) := by
    calc
      _ = ∑_l∈G.lines c,(r-1) := by
        apply sum_congr rfl
        rintro l hl
        obtain ⟨x,_,rfl⟩ := mem_image.mp hl
        exact G.line_size h x c
      _ = _ := by simp
  change ∑l∈G.lines c,l.card=(r-1)^2 at count
  rw [num,pow_two] at count
  exact Nat.eq_of_mul_eq_mul_right (by have := h.colors; omega) count

/-- Lemma 6.4. Saturating the two neighbor counts forces the monochromatic
lines in every direction to partition the points, with single intersections
between lines of different directions. -/
theorem lemma6_4 (h : G.PlaneCounts) : G.PlaneColoring := by
  have size {c l} (hl : l∈G.lines c) : l.card=r-1 := by
    obtain ⟨x,_,rfl⟩ := mem_image.mp hl
    exact G.line_size h x c
  refine ⟨h.colors,h.points,h.complete,fun _ _=>size,G.class_size h,?_,?_,?_⟩
  · intro c x
    exact ⟨G.line x c,⟨mem_image_of_mem _ (mem_univ x),G.mem_line.mpr (Or.inl rfl)⟩,
      fun l hit=>(G.line_through h hit.1 hit.2).symm⟩
  · intro c d diff l hl m hm
    have bound := G.line_intersection_le h diff hl hm
    have inj : Set.InjOn (fun x=>G.line x d) (l : Set V) := by
      intro x hx y hy same
      let m' := G.line x d
      have cap := G.line_intersection_le h diff hl (l:=l) (m:=m') (mem_image_of_mem _ (mem_univ x))
      apply card_le_one.mp cap x (mem_inter.mpr ⟨hx,G.mem_line.mpr (Or.inl rfl)⟩) y
      refine mem_inter.mpr ⟨hy,?_⟩
      change y∈G.line x d
      change G.line x d=G.line y d at same
      rw [same]; exact G.mem_line.mpr (Or.inl rfl)
    have eq : l.image (fun x=>G.line x d)=G.lines d := by
      apply eq_of_subset_of_card_le (image_subset_image (subset_univ _))
      rw [card_image_of_injOn inj]
      change (G.lines d).card≤l.card
      rw [G.class_size h,size hl]
    rw [←eq] at hm
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hm
    have nonempty : (l∩G.line x d).Nonempty := ⟨x,mem_inter.mpr ⟨hx,G.mem_line.mpr (Or.inl rfl)⟩⟩
    exact le_antisymm bound (card_pos.mpr nonempty)
  · intro x y ne
    have someColor := h.complete ne
    cases col : G.color x y with
    | none => simp [col] at someColor
    | some c =>
      refine ⟨c,⟨G.line x c,mem_image_of_mem _ (mem_univ x),G.mem_line.mpr (Or.inl rfl),G.mem_line.mpr (Or.inr col)⟩,?_⟩
      rintro d ⟨l,hl,hx,hy⟩
      rw [←G.line_through h hl hx] at hy
      exact Option.some.inj (((G.mem_line.mp hy).resolve_left ne.symm).symm.trans col)

end
end ColorfulKK.Graph
