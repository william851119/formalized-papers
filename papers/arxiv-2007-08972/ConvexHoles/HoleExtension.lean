import ConvexHoles.WedgeGeometry
import ConvexHoles.HoleFreeEquivalence

namespace ConvexHoles
open Finset
open scoped Classical
noncomputable section

/-- A point of a general-position configuration already in the hull of a
hole is one of its vertices. -/
theorem points_in_hole_hull {d : ℕ} {V Q : Finset (Space d)} (gp : GeneralPosition V)
    (hole : IsHole V Q) {x : Space d} (xv : x∈V) (hull : x∈convexHull ℝ (Q:Set _)) : x∈Q := by
  by_contra out
  have sub : insert x Q⊆V := Finset.insert_subset xv hole.1
  have extra := interior_of_redundant_vertex gp sub (mem_insert_self x Q)
    (by simpa [erase_insert out] using hull)
  have eq : convexHull ℝ (↑(insert x Q) : Set (Space d))=convexHull ℝ (Q : Set (Space d)) := by
    apply le_antisymm
    · refine convexHull_min ?_ (convex_convexHull ..)
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl|h
      · exact hull
      · exact subset_convexHull ℝ _ h
    · exact convexHull_mono (Finset.coe_subset.mpr (subset_insert ..))
  rw [convInterior,eq] at extra
  exact Set.disjoint_left.mp hole.2.2 xv extra

/-- Extend a hole by an actual point whenever any extension in convex
position exists. Minimizing the number of ambient points in its convex
hull produces an empty extension with all the original vertices. -/
theorem extend_hole {V Q : Finset (Space 2)} (gp : GeneralPosition V) (hole : IsHole V Q)
    {x : Space 2} (xv : x∈V) (xq : x∉Q) (cv : ConvexPosition (insert x Q)) :
    ∃ y∈V, y∉Q ∧ IsHole V (insert y Q) ∧ y∈convexHull ℝ ((insert x Q : Finset _):Set _) := by
  let hull (z : Space 2) : Set (Space 2) := convexHull ℝ (↑(insert z Q) : Set (Space 2))
  let count (z : Space 2) := V.filter (·∈hull z)
  let candidates := V.filter (fun z => z∉Q ∧ z∈hull x ∧ ConvexPosition (insert z Q))
  have xh : x∈hull x := subset_convexHull ℝ _ (mem_insert_self ..)
  obtain ⟨y,hy,minimal⟩ := candidates.exists_min_image (fun z => (count z).card)
    ⟨x,mem_filter.mpr ⟨xv,xq,xh,cv⟩⟩
  obtain ⟨yv,yq,yh,yconv⟩ := mem_filter.mp hy
  refine ⟨y,yv,yq,⟨insert_subset yv hole.1,yconv,Set.disjoint_left.mpr ?_⟩,yh⟩
  intro z zv zin
  have zy : z≠y := fun eq => extreme_outside_interior (yconv y (mem_insert_self ..)) (eq ▸ zin)
  have zq : z∉Q := fun h => extreme_outside_interior (yconv z (mem_insert_of_mem h)) zin
  have zn : z∉convexHull ℝ (Q:Set _) := fun h => zq (points_in_hole_hull gp hole zv h)
  have zh : z∈hull y := interior_subset zin
  have nest {a b : Space 2} (inside : a∈hull b) : hull a⊆hull b := by
    refine convexHull_min ?_ (convex_convexHull ..)
    intro u hu
    rcases mem_insert.mp hu with rfl|h
    · exact inside
    · exact subset_convexHull ℝ _ (mem_insert_of_mem h)
  have keep : ConvexPosition (insert z Q) := by
    intro w hw
    rcases mem_insert.mp hw with rfl|hq
    · apply (extreme_iff_not_in_erase (mem_insert_self w Q)).mpr
      simpa [erase_insert zq] using zn
    · exact inter_extremePoints_subset_extremePoints_of_subset (nest zh)
        ⟨subset_convexHull ℝ _ (mem_insert_of_mem hq),yconv _ (mem_insert_of_mem hq)⟩
  have cut : y∉hull z := by
    have ex := (convex_convexHull ℝ (↑(insert y Q) : Set (Space 2))).mem_extremePoints_iff_convex_diff.mp
      (yconv y (mem_insert_self ..))
    have sub : hull z⊆hull y \ {y} := by
      apply convexHull_min _ ex.2
      intro a ha
      rcases mem_insert.mp ha with rfl|h
      · exact ⟨zh,zy⟩
      · exact ⟨subset_convexHull ℝ _ (mem_insert_of_mem h),fun e => yq (e ▸ h)⟩
    exact fun h => (sub h).2 rfl
  have sub : count z ⊂ count y := by
    apply Finset.ssubset_iff_subset_ne.mpr
    refine ⟨fun w hw => mem_filter.mpr ⟨(mem_filter.mp hw).1,nest zh (mem_filter.mp hw).2⟩,?_⟩
    intro eq
    have inside : y∈count y := mem_filter.mpr ⟨yv,subset_convexHull ℝ _ (mem_insert_self ..)⟩
    exact cut (mem_filter.mp (eq ▸ inside : y∈count z)).2
  have cz : z∈candidates := mem_filter.mpr ⟨zv,zq,nest yh zh,keep⟩
  exact (minimal z cz).not_gt (Finset.card_lt_card sub)

/-- Consequence of Observation 6(i): an extension of a divided quadrilateral
in convex position forces a divided pentagon hole in the same point set. -/
theorem divided_pentagon_of_convex_extension {A B Q : Finset (Space 2)} (gp : GeneralPosition (A∪B))
    (hole : Q∈holes (A∪B) 4) (both : (Q∩A).Nonempty ∧ (Q∩B).Nonempty)
    {x : Space 2} (xv : x∈A∪B) (xq : x∉Q) (cv : ConvexPosition (insert x Q)) :
    (dividedHoles A B).Nonempty := by
  obtain ⟨card,hq⟩ := mem_holes.mp hole
  obtain ⟨y,_,new,hole,_⟩ := extend_hole gp hq xv xq cv
  refine ⟨insert y Q,mem_filter.mpr ⟨mem_holes.mpr ⟨by rw [card_insert_of_notMem new,card],hole⟩,?_,?_⟩⟩
  · obtain ⟨a,ha⟩ := both.1
    exact ⟨a,mem_inter.mpr ⟨mem_insert_of_mem (mem_inter.mp ha).1,(mem_inter.mp ha).2⟩⟩
  · obtain ⟨b,hb⟩ := both.2
    exact ⟨b,mem_inter.mpr ⟨mem_insert_of_mem (mem_inter.mp hb).1,(mem_inter.mp hb).2⟩⟩

end
end ConvexHoles
