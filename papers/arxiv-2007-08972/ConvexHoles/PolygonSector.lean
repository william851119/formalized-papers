import ConvexHoles.HoleExtension
import ConvexHoles.SignatureTriangles

namespace ConvexHoles
open Finset
open scoped Classical
noncomputable section

/-- A sector across the closing edge of a counterclockwise quadrilateral,
defined by the three directed lines of Aichholzer et al., §4. -/
def quadrilateralSector (a b c d : Space 2) : Set (Space 2) :=
  {x | 0<planarOrientation a b x ∧ 0<planarOrientation a d x ∧ 0<planarOrientation c d x}

private theorem cyclic_signs {a b c : Space 2} (h : 0<planarOrientation a b c) :
    0<planarOrientation b c a ∧ 0<planarOrientation c a b := by
  rw [←orientation_cyclic b c a,←orientation_cyclic a b c]
  exact ⟨h,h⟩

theorem sector_remaining {a b c d x : Space 2} (abc : 0<planarOrientation a b c)
    (abd : 0<planarOrientation a b d) (acd : 0<planarOrientation a c d)
    (bcd : 0<planarOrientation b c d) (sec : x∈quadrilateralSector a b c d) :
    0<planarOrientation a c x ∧ 0<planarOrientation b c x ∧ 0<planarOrientation b d x := by
  obtain ⟨abx,adx,cdx⟩ := sec
  let U := planarOrientation a c d
  let V := planarOrientation a b c
  let D := planarOrientation a b d
  let X := planarOrientation a x d
  let Y := planarOrientation a b x
  let W := planarOrientation b c d
  let H := planarOrientation c d x
  have Xn : X<0 := by dsimp [X]; rw [orientation_swap a d x]; exact neg_neg_of_pos adx
  have a1 : D*planarOrientation a c x=U*Y-V*X := by dsimp [D,U,Y,V,X,planarOrientation]; ring
  have a2 : U*planarOrientation b d x=D*H-W*X := by dsimp [U,D,H,W,X,planarOrientation]; ring
  have a3 : U*planarOrientation b c x=(D-U)*H+(U-X)*W := by dsimp [U,D,H,W,X,planarOrientation]; ring
  have a4 : D*planarOrientation b c x=(U-D)*Y+V*(D-X) := by dsimp [D,U,Y,V,X,planarOrientation]; ring
  have up : 0<U := acd
  have vp : 0<V := abc
  have dp : 0<D := abd
  have yp : 0<Y := abx
  have wp : 0<W := bcd
  have hp : 0<H := cdx
  refine ⟨(mul_pos_iff_of_pos_left dp).mp (a1 ▸ sub_pos.mpr ((mul_neg_of_pos_of_neg vp Xn).trans
    (mul_pos up yp))),?_,(mul_pos_iff_of_pos_left up).mp (a2 ▸ sub_pos.mpr
      ((mul_neg_of_pos_of_neg wp Xn).trans (mul_pos dp hp)))⟩
  rcases le_total D U with lo|hi
  · apply (mul_pos_iff_of_pos_left dp).mp
    rw [a4]
    exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr lo) yp.le)
      (mul_pos vp (sub_pos.mpr (Xn.trans dp)))
  · apply (mul_pos_iff_of_pos_left up).mp
    rw [a3]
    exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hi) hp.le)
      (mul_pos (sub_pos.mpr (Xn.trans up)) wp)

private theorem vertex_at_corner (S : Finset (Space 2)) (p q r : Space 2) (hq : q∈S)
    (pos : ∀ y∈S, y≠q → 0<planarOrientation p q y+planarOrientation q r y) :
    q∈(convexHull ℝ (S : Set _)).extremePoints ℝ := by
  apply vertex_of_strict_max S (-(orientationHeight p q+orientationHeight q r)) hq
  intro y hy ne
  change -(orientationHeight p q y+orientationHeight q r y)< -(orientationHeight p q q+orientationHeight q r q)
  simp only [orientationHeight_apply,orientation_left,orientation_right,add_zero,neg_lt_neg_iff]
  exact pos y hy ne

theorem convex_five_in_sector {a b c d x : Space 2} (abc : 0<planarOrientation a b c)
    (abd : 0<planarOrientation a b d) (acd : 0<planarOrientation a c d)
    (bcd : 0<planarOrientation b c d) (sec : x∈quadrilateralSector a b c d) :
    ConvexPosition ({a,b,c,d,x} : Finset _) := by
  obtain ⟨acx,bcx,bdx⟩ := sector_remaining abc abd acd bcd sec
  obtain ⟨abx,adx,cdx⟩ := sec
  have ⟨_,cab⟩ := cyclic_signs abc
  have ⟨_,dab⟩ := cyclic_signs abd
  have ⟨_,xab⟩ := cyclic_signs abx
  have ⟨cda,dac⟩ := cyclic_signs acd
  have ⟨cxa,xac⟩ := cyclic_signs acx
  have ⟨dxa,xad⟩ := cyclic_signs adx
  have ⟨cdb,dbc⟩ := cyclic_signs bcd
  have ⟨cxb,xbc⟩ := cyclic_signs bcx
  have ⟨dxb,xbd⟩ := cyclic_signs bdx
  have ⟨dxc,xcd⟩ := cyclic_signs cdx
  have bca := (cyclic_signs abc).1
  have bda := (cyclic_signs abd).1
  have bxa := (cyclic_signs abx).1
  intro y hy
  simp only [mem_insert,mem_singleton] at hy
  rcases hy with h|h|h|h|h <;> subst y
  · apply vertex_at_corner _ x a b (by simp)
    intro y hy ne
    simp only [mem_insert,mem_singleton] at hy
    rcases hy with h|h|h|h|h <;> subst y <;> try simp only [orientation_left,orientation_right,add_zero,zero_add]
    all_goals first | contradiction | assumption | exact add_pos (by assumption) (by assumption)
  · apply vertex_at_corner _ a b c (by simp)
    intro y hy ne
    simp only [mem_insert,mem_singleton] at hy
    rcases hy with h|h|h|h|h <;> subst y <;> try simp only [orientation_left,orientation_right,add_zero,zero_add]
    all_goals first | contradiction | assumption | exact add_pos (by assumption) (by assumption)
  · apply vertex_at_corner _ b c d (by simp)
    intro y hy ne
    simp only [mem_insert,mem_singleton] at hy
    rcases hy with h|h|h|h|h <;> subst y <;> try simp only [orientation_left,orientation_right,add_zero,zero_add]
    all_goals first | contradiction | assumption | exact add_pos (by assumption) (by assumption)
  · apply vertex_at_corner _ c d x (by simp)
    intro y hy ne
    simp only [mem_insert,mem_singleton] at hy
    rcases hy with h|h|h|h|h <;> subst y <;> try simp only [orientation_left,orientation_right,add_zero,zero_add]
    all_goals first | contradiction | assumption | exact add_pos (by assumption) (by assumption)
  · apply vertex_at_corner _ d x a (by simp)
    intro y hy ne
    simp only [mem_insert,mem_singleton] at hy
    rcases hy with h|h|h|h|h <;> subst y <;> try simp only [orientation_left,orientation_right,add_zero,zero_add]
    all_goals first | contradiction | assumption | exact add_pos (by assumption) (by assumption)

/-- Observation 6(i), with the actual three-line open sector and no generic
position assumption on axes. -/
theorem divided_sector_empty {A B : Finset (Space 2)} (gp : GeneralPosition (A∪B))
    (no : ¬(dividedHoles A B).Nonempty) {a b c d : Space 2}
    (abc : 0<planarOrientation a b c) (abd : 0<planarOrientation a b d)
    (acd : 0<planarOrientation a c d) (bcd : 0<planarOrientation b c d)
    (hole : ({a,b,c,d} : Finset _)∈holes (A∪B) 4)
    (both : (({a,b,c,d}:Finset _)∩A).Nonempty ∧ (({a,b,c,d}:Finset _)∩B).Nonempty) :
    Disjoint ((A∪B:Finset _) : Set (Space 2)) (quadrilateralSector a b c d) := by
  apply Set.disjoint_left.mpr
  intro x xv sec
  have shade := convex_five_in_sector abc abd acd bcd sec
  have order : insert x ({a,b,c,d}:Finset _) = {a,b,c,d,x} := by ext z; simp only [mem_insert,mem_singleton]; tauto
  apply no (divided_pentagon_of_convex_extension gp hole both xv ?_ (order ▸ shade))
  intro h
  obtain ⟨one,_,three⟩ := sec
  simp only [mem_insert,mem_singleton] at h
  rcases h with h|h|h|h <;> subst x <;> simp_all only [orientation_left,orientation_right,lt_irrefl]

theorem outside_quad {a b c d x y : Space 2}
    (abc : 0<planarOrientation a b c) (abd : 0<planarOrientation a b d)
    (acd : 0<planarOrientation a c d) (bcd : 0<planarOrientation b c d)
    (sec : x∈quadrilateralSector a b c d)
    (inside : y∈convexHull ℝ ({a,b,c,d,x} : Set (Space 2)))
    (out : y∉convexHull ℝ ({a,b,c,d} : Set (Space 2))) :
    0≤planarOrientation a b y ∧ 0<planarOrientation a d y ∧ 0≤planarOrientation c d y := by
  obtain ⟨_,bcx,_⟩ := sector_remaining abc abd acd bcd sec
  obtain ⟨abx,_,cdx⟩ := sec
  have bca := (cyclic_signs abc).1
  have cda := (cyclic_signs acd).1
  have cdb := (cyclic_signs bcd).1
  have leftAB : 0≤planarOrientation a b y := by
    apply hull_on_left _ inside
    intro z hz
    rcases hz with rfl|rfl|rfl|rfl|rfl <;> first | exact le_of_lt (by assumption) | simp
  have leftBC : 0≤planarOrientation b c y := by
    apply hull_on_left _ inside
    intro z hz
    rcases hz with rfl|rfl|rfl|rfl|rfl <;> first | exact le_of_lt (by assumption) | simp
  have leftCD : 0≤planarOrientation c d y := by
    apply hull_on_left _ inside
    intro z hz
    rcases hz with rfl|rfl|rfl|rfl|rfl <;> first | exact le_of_lt (by assumption) | simp
  refine ⟨leftAB,?_,leftCD⟩
  by_contra! deny
  apply out
  by_cases side : 0≤planarOrientation c a y
  · have tri := (mem_triangle_iff_sides abc).mpr ⟨leftAB,leftBC,side⟩
    apply (convexHull_mono (𝕜:=ℝ) (show ({a,b,c}:Set _)⊆{a,b,c,d} by
      intro z hz; rcases hz with rfl|rfl|rfl <;> simp))
    exact tri
  · have flip (p q r : Space 2) : planarOrientation q p r= -planarOrientation p q r := by
      unfold planarOrientation; ring
    apply (convexHull_mono (𝕜:=ℝ) (show ({a,c,d}:Set _)⊆{a,b,c,d} by
      intro z hz; rcases hz with rfl|rfl|rfl <;> simp))
    apply (mem_triangle_iff_sides acd).mpr
    rw [flip a d y,flip c a y]
    exact ⟨neg_nonneg.mpr (le_of_not_ge side),leftCD,neg_nonneg.mpr deny⟩

/-- Observation 6(ii). If a quadrilateral hole of A has no A-point in
its sector, any B-point there produces a divided pentagon. -/
theorem monochrome_sector_empty {A B : Finset (Space 2)} (gp : GeneralPosition (A∪B))
    (L : Space 2 →ₗ[ℝ] ℝ) (sep : ∀ a∈A,∀ b∈B,L a<L b)
    (no : ¬(dividedHoles A B).Nonempty) {a b c d : Space 2}
    (abc : 0<planarOrientation a b c) (abd : 0<planarOrientation a b d)
    (acd : 0<planarOrientation a c d) (bcd : 0<planarOrientation b c d)
    (hole : ({a,b,c,d} : Finset _)∈holes A 4)
    (empty : Disjoint (A:Set (Space 2)) (quadrilateralSector a b c d)) :
    Disjoint (B:Set (Space 2)) (quadrilateralSector a b c d) := by
  let Q : Finset (Space 2) := {a,b,c,d}
  have full : Q∈holes (A∪B) 4 := holes_of_separation subset_union_left L
    (fun a ha b hb outside => sep a ha b ((mem_union.mp hb).resolve_left outside)) 4 hole
  obtain ⟨four,hole'⟩ := mem_holes.mp full
  have sA := (mem_holes.mp hole).2.1
  have inA : a∈A := sA (by simp)
  apply Set.disjoint_left.mpr
  intro x xb sec
  have xq : x∉Q := fun hx => (sep x (sA hx) x xb).false
  have order : insert x Q={a,b,c,d,x} := by ext z; simp only [Q,mem_insert,mem_singleton]; tauto
  have cv : ConvexPosition (insert x Q) := order ▸ convex_five_in_sector abc abd acd bcd sec
  obtain ⟨y,yv,yq,hy,inside⟩ := extend_hole gp hole' (mem_union_right A xb) xq cv
  have outside : y∉convexHull ℝ (Q:Set (Space 2)) :=
    fun h => yq (points_in_hole_hull gp hole' yv h)
  rw [order] at inside
  have pos := outside_quad abc abd acd bcd sec (by simpa using inside) (by simpa [Q] using outside)
  have nzero {p q : Space 2} (hp : p∈Q) (hq : q∈Q) (pq : p≠q) : planarOrientation p q y≠0 :=
    orientation_nonzero gp (hole'.1 hp) (hole'.1 hq) yv pq
      (fun e => yq (e ▸ hp)) (fun e => yq (e ▸ hq))
  have ab : a≠b := fun eq => by subst b; simp [planarOrientation] at abc
  have cd : c≠d := fun eq => by subst d; simp at bcd
  have ym : y∈quadrilateralSector a b c d := ⟨lt_of_le_of_ne pos.1 (nzero (by simp [Q]) (by simp [Q]) ab).symm,
    pos.2.1,lt_of_le_of_ne pos.2.2 (nzero (by simp [Q]) (by simp [Q]) cd).symm⟩
  have yB : y∈B := (mem_union.mp yv).resolve_left (fun ya => Set.disjoint_left.mp empty ya ym)
  apply no
  refine ⟨insert y Q,mem_filter.mpr ⟨mem_holes.mpr ⟨by rw [card_insert_of_notMem yq,four],hy⟩,?_,?_⟩⟩
  · exact ⟨a,mem_inter.mpr ⟨mem_insert_of_mem (by simp [Q]),inA⟩⟩
  · exact ⟨y,mem_inter.mpr ⟨mem_insert_self ..,yB⟩⟩

end
end ConvexHoles
