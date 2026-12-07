import ConvexHoles.ValtrFaces
import ConvexHoles.FacetSupport
import Mathlib.Analysis.Convex.KreinMilman

namespace ConvexHoles.Valtr
open Finset Set
open scoped Classical
noncomputable section

variable {d : ℕ}

/-- The points of the original set in the convex hull other than its
selected vertices. Counting the closed hull also handles points on faces. -/
def extra (V Y : Finset (Space d)) : Finset (Space d) :=
  V.filter fun x => x∈convexHull ℝ (Y:Set _) ∧ x∉Y

theorem extra_mem {x : Space d} {V Y : Finset (Space d)} :
    x∈extra V Y ↔ x∈V ∧ x∈convexHull ℝ (Y:Set _) ∧ x∉Y := mem_filter

theorem minimal_shell (V : Finset (Space d)) (m : ℕ)
    (start : ∃ Y⊆V, Y.card=m ∧ ConvexPosition Y) :
    ∃ Y⊆V, Y.card=m ∧ ConvexPosition Y ∧
      ∀ B⊆V, B.card=m → ConvexPosition B → (extra V Y).card≤(extra V B).card := by
  let s := (V.powersetCard m).filter ConvexPosition
  have mem (Y : Finset (Space d)) : Y∈s ↔ Y⊆V ∧ Y.card=m ∧ ConvexPosition Y := by
    simp [s,and_assoc]
  obtain ⟨A,hA⟩ := start
  obtain ⟨Y,Ys,h⟩ := exists_min_image s (fun B => (extra V B).card) ⟨A,(mem A).mpr hA⟩
  obtain ⟨sub,card,conv⟩ := (mem Y).mp Ys
  exact ⟨Y,sub,card,conv,fun B bv bc cp => h B ((mem B).mpr ⟨bv,bc,cp⟩)⟩

theorem fewer_extra {V Y B : Finset (Space d)} (outer : ConvexPosition Y)
    (inside : (B:Set (Space d))⊆convexHull ℝ (Y:Set _))
    {a : Space d} (selected : a∈B) (old : a∈extra V Y) :
    (extra V B).card < (extra V Y).card := by
  have hull := convexHull_min inside (convex_convexHull ℝ (Y:Set (Space d)))
  apply Finset.card_lt_card
  have sub : extra V B ⊆ extra V Y := by
    intro x hx
    obtain ⟨v,hb,nb⟩ := extra_mem.mp hx
    refine extra_mem.mpr ⟨v,hull hb,fun hy => nb ?_⟩
    exact extremePoints_convexHull_subset
      (inter_extremePoints_subset_extremePoints_of_subset hull ⟨hb,outer x hy⟩)
  exact (Finset.ssubset_iff_of_subset sub).mpr ⟨a,old,fun h => (extra_mem.mp h).2.2 selected⟩

/-- Valtr's outer halfspace contains no unselected interior points once
all the inner points on the cutting plane have been included. -/
theorem empty_cut [NeZero d] {V Y G U : Finset (Space d)} (f : Space d →ₗ[ℝ] ℝ) (t : ℝ)
    (outer : ConvexPosition Y) (gv : G⊆V) (uv : U⊆V)
    (inside : (↑(G∪U):Set (Space d))⊆convexHull ℝ (Y:Set _))
    (cv : ConvexPosition (G∪U)) (side : ∀ x∈G∪U,t≤f x)
    (noHigher : ∀ x∈extra V Y, f x≤t) (includeFace : ∀ x∈extra V Y, f x=t → x∈G) :
    IsHole V (G∪U) := by
  have hull := convexHull_min inside (convex_convexHull ℝ (Y:Set (Space d)))
  have above : convexHull ℝ (↑(G∪U):Set (Space d)) ⊆ {x | t≤f x} :=
    convexHull_min (fun x hx => side x hx) (convex_halfSpace_ge f.isLinear _)
  refine ⟨Finset.union_subset gv uv,cv,Set.disjoint_left.mpr ?_⟩
  intro x vx interior
  have hx := interior_subset interior
  by_cases y : x∈Y
  · exact extreme_outside_interior (outer x y) (interior_mono hull interior)
  · have member := extra_mem.mpr ⟨vx,hull hx,y⟩
    have plane := (noHigher x member).antisymm (above hx)
    exact extreme_outside_interior (cv x (mem_union_left _ (includeFace x member plane))) interior

/-- Affinely independent points in a general-position sample form a convex position set. -/
theorem small_convex_position {V G : Finset (Space d)} (gp : GeneralPosition V) (gv : G⊆V)
    (size : G.card≤d+1) : ConvexPosition G := by
  let S := (G : Set (Space d))
  let K := convexHull ℝ S
  have vertices : K.extremePoints ℝ ⊆ S := extremePoints_convexHull_subset
  have finite := G.finite_toSet.subset vertices
  have eq := closure_convexHull_extremePoints (G.finite_toSet.isCompact_convexHull ℝ) (convex_convexHull ℝ S)
  rw [(finite.isCompact_convexHull ℝ).isClosed.closure_eq] at eq
  intro x hx
  by_contra outside
  let i : ↥G := ⟨x,hx⟩
  have aff := (affineIndependent_of_generalPosition gp gv size).notMem_affineSpan_diff i Set.univ
  apply aff
  apply convexHull_subset_affineSpan
  have inc : K.extremePoints ℝ ⊆ (fun z : ↥G => (z : Space d)) '' (Set.univ \ {i}) := by
    intro y hy
    refine ⟨⟨y,vertices hy⟩,⟨Set.mem_univ _,?_⟩,rfl⟩
    intro same
    have e : y=x := congrArg Subtype.val (Set.mem_singleton_iff.mp same)
    exact outside (e ▸ hy)
  apply convexHull_mono inc
  rw [eq]
  exact subset_convexHull ℝ S hx

end
end ConvexHoles.Valtr
