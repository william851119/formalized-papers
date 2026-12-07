import ConvexHoles.ReflexAdjacent
import ConvexHoles.AdjacentWindow

namespace ConvexHoles
open Finset Set ReflexWindow
open scoped Classical
noncomputable section

/-- For the two-outer-left side of Proposition 21, a reflex pair with
nonempty constituents cannot leave a further right vertex in the third
sector. The two outer vertices belong to the triangle of boundary rays,
and their sector is empty by Lemma 19(iii). -/
theorem left_outer_reflex_impossible {A B : Finset (Space 2)} (gp : GeneralPosition (A∪B))
    (sep : ∀a∈A,∀b∈B,a 0<b 0) (crit : CriticalSplit A B) (nb : ¬ConvexPosition B)
    (outer : (outerIn A B).card=2) {c u m v : Space 2} (ca : c∈A) (ua : u∈A) (ma : m∈A) (va : v∈A)
    (one : 0<planarOrientation c u m) (two : 0<planarOrientation c m v) (three : 0<planarOrientation c v u)
    (occ₁ : (B.filter (·∈planarWedge c u m)).Nonempty) (occ₂ : (B.filter (·∈planarWedge c m v)).Nonempty)
    (other : ∃z∈B,z∉planarWedge c u m ∪ planarWedge c m v) : False := by
  have total : planarOrientation u m v=planarOrientation c u m+planarOrientation c m v+planarOrientation c v u := by
    unfold planarOrientation
    ring
  have ori : 0<planarOrientation u m v := by linarith
  have T : c∈convexHull ℝ ({u,m,v}:Set _) :=
    (mem_triangle_iff_sides ori).mpr ⟨by rw [←orientation_cyclic c u m]; exact one.le,
      by rw [←orientation_cyclic c m v]; exact two.le,by rw [←orientation_cyclic c v u]; exact three.le⟩
  have cu : u≠c := by rintro rfl; simp [planarOrientation] at one
  have cm : m≠c := by rintro rfl; simp at one
  have cv : v≠c := by rintro rfl; simp at two
  have sub : ({u,m,v}:Finset _) ⊆ A.erase c := insert_subset (mem_erase.mpr ⟨cu,ua⟩)
    (insert_subset (mem_erase.mpr ⟨cm,ma⟩) (singleton_subset_iff.mpr (mem_erase.mpr ⟨cv,va⟩)))
  have dis : Disjoint A B := Finset.disjoint_left.mpr (fun x xa xb=>(sep x xa x xb).false)
  have support := critical_vertices_subset crit dis nb ca sub (by simpa using T)
  have inner := convexHull_mono (𝕜:=ℝ) (Finset.coe_subset.mpr sub) (by simpa using T)
  have co : c∉outerIn A B := inside_not_outer ca inner
  obtain ⟨a,b,ab,edge⟩ := Finset.card_eq_two.mp outer
  have oa : a∈outerIn A B := by simp [edge]
  have ob : b∈outerIn A B := by simp [edge]
  let f := (EuclideanSpace.proj (𝕜:=ℝ) (ι:=Fin 2) 0).toLinearMap.toAffineMap
  have empty := critical_edge_wedge gp f sep (mem_filter.mp oa).1 (mem_filter.mp ob).1 ca ab
    (fun e=>co (e ▸ oa)) (fun e=>co (e ▸ ob)) (mem_filter.mp oa).2 (mem_filter.mp ob).2 (by
      intro x xa ex
      have xo : x∈outerIn A B := mem_filter.mpr ⟨xa,ex⟩
      simpa [edge] using xo)
  obtain ⟨z,zb,zo⟩ := other
  have misses := mt (reflex_wedges one two three).mpr zo
  have x₃ : z∈planarWedge c v u := by
    have side₁ := lt_of_not_ge (fun le=>misses (Or.inr le))
    have side₂ := lt_of_not_ge (fun le=>misses (Or.inl le))
    apply (mem_wedge_iff_sides three).mpr
    constructor
    · rw [orientation_swap c z v]; linarith
    · rw [orientation_swap c u z]; linarith
  have hit {x y : Space 2} (ex : (B.filter (·∈planarWedge c x y)).Nonempty) :
      ¬Disjoint (planarWedge c x y) (B:Set _) := by
    obtain ⟨p,hp⟩ := ex
    exact fun d=>Set.disjoint_left.mp d (mem_filter.mp hp).2 (mem_filter.mp hp).1
  have miss₁ := hit occ₁
  have miss₂ := hit occ₂
  have miss₃ : ¬Disjoint (planarWedge c v u) (B:Set _) := fun d=>Set.disjoint_left.mp d x₃ zb
  have aa := support oa
  have bb := support ob
  simp only [Finset.mem_insert,Finset.mem_singleton] at aa bb
  rcases aa with rfl|rfl|rfl <;> rcases bb with rfl|rfl|rfl
  all_goals first | contradiction | exact miss₁ empty | exact miss₂ empty | exact miss₃ empty |
    rw [wedge_swap] at empty <;> first | exact miss₁ empty | exact miss₂ empty | exact miss₃ empty

/-- The adjacent-double instance used by both critical-set propositions.
One of the two colors has two outer vertices. -/
theorem critical_adjacent_doubles {A B : Finset (Space 2)} (gp : GeneralPosition (A∪B))
    (xinj : Set.InjOn (fun p : Space 2=>p 0) (A∪B : Finset _))
    (sep : ∀a∈A,∀b∈B,a 0<b 0) (many : 5≤B.card)
    (crit : CriticalSplit A B) (na : ¬ConvexPosition A) (nb : ¬ConvexPosition B)
    (outer : (outerIn A B).card=2 ∨ (outerIn B A).card=2) {c u m v : Space 2}
    (ca : c∈A) (ua : u∈A) (ma : m∈A) (va : v∈A) (forward : c 0<m 0)
    (one : 0<planarOrientation c u m) (two : 0<planarOrientation c m v)
    (clean₁ : ∀a∈A,a∈planarWedge c u m → a=c ∨ a=u ∨ a=m)
    (clean₂ : ∀a∈A,a∈planarWedge c m v → a=c ∨ a=m ∨ a=v)
    (two₁ : (B.filter (·∈planarWedge c u m)).card=2)
    (two₂ : (B.filter (·∈planarWedge c m v)).card=2) : (dividedHoles A B).Nonempty := by
  have cu : c≠u := by rintro rfl; simp [planarOrientation] at one
  have cv : c≠v := by rintro rfl; simp at two
  have uv : u≠v := by rintro rfl; rw [orientation_swap] at two; linarith
  have nz := orientation_nonzero (generalPosition_subset gp Finset.subset_union_left) ca ua va cu cv uv
  rcases lt_or_gt_of_ne nz with negative|positive
  · have reflex : 0<planarOrientation c v u := by rw [orientation_swap]; linarith
    rcases outer with lhs|rhs
    · obtain ⟨S⟩ := two_sector_sample gp xinj sep many ca ua ma va one two uv clean₁ clean₂ two₁ two₂
      exact False.elim (left_outer_reflex_impossible gp sep crit nb lhs ca ua ma va one two reflex
        (card_pos.mp (by omega)) (card_pos.mp (by omega)) ⟨S.points.point 8,S.right 8 (by decide),S.outside⟩)
    · exact critical_reflex_adjacent_doubles gp xinj sep many crit na rhs ca ua ma va forward one two reflex
        clean₁ clean₂ two₁ two₂
  · exact convex_adjacent_doubles gp xinj sep many ca ua ma va one two positive clean₁ clean₂ two₁ two₂

end
end ConvexHoles
