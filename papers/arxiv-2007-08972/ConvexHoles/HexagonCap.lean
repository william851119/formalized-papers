import ConvexHoles.HexagonSector
import ConvexHoles.HexagonMinimal

namespace ConvexHoles.Hexagon
open Finset
open scoped Classical
noncomputable section

/-- The open three-sector across ac of a counterclockwise triangle abc. -/
def threeSector (a b c : Pt) := {x : Pt | 0<planarOrientation a b x ∧
  0<planarOrientation a c x ∧ 0<planarOrientation b c x}

/-- Attach the selected outer vertices to the empty triangle across its
supporting edge. Valtr's sector induction uses two or three such vertices. -/
theorem attach_sector_vertices {V Y T : Finset Pt} (gp : GeneralPosition V)
    (yv : Y⊆V) (outer : ConvexPosition Y) {a b c : Pt}
    (ori : 0<planarOrientation a b c) (hole : IsHole V ({a,b,c}:Finset Pt))
    (inside : ({a,b,c}:Set Pt)⊆convexHull ℝ (Y:Set Pt))
    (support : ∀z∈Valtr.extra V Y,0≤planarOrientation c a z)
    (chosen : T⊆Y.filter (·∈threeSector a b c)) :
    (({a,b,c}:Finset Pt)∪T).card=3+T.card ∧ IsHole V (({a,b,c}:Finset Pt)∪T) := by
  let G : Finset Pt := {a,b,c}
  have g_in : (G:Set Pt)⊆convexHull ℝ (Y:Set Pt) := by simpa [G] using inside
  have ty := chosen.trans (filter_subset ..)
  have sec {z} (hz : z∈T) : z∈threeSector a b c := (mem_filter.mp (chosen hz)).2
  have ab : a≠b := by intro eq; simp [eq,planarOrientation] at ori
  have ac : a≠c := by intro eq; rw [←eq,orientation_left] at ori; exact ori.false
  have bc : b≠c := by intro eq; rw [←eq,orientation_right] at ori; exact ori.false
  have size : G.card=3 := by simp [G,ab,ac,bc]
  let Q := G∪T
  have loc : (Q:Set Pt)⊆convexHull ℝ (Y:Set Pt) :=
    fun x h => (mem_union.mp h).elim (fun e => g_in e) (fun e => subset_convexHull ℝ _ (ty e))
  have hull := convexHull_min loc (convex_convexHull ℝ _)
  have side₁ {z} (hz : z∈Q) (za : z≠a) (zb : z≠b) : 0<planarOrientation a b z := by
    rcases mem_union.mp hz with old|new
    · have zc : z=c := by simpa [G,za,zb] using old
      exact zc ▸ ori
    · exact (sec new).1
  have side₂ {z} (hz : z∈Q) (zb : z≠b) (zc : z≠c) : 0<planarOrientation b c z := by
    rcases mem_union.mp hz with old|new
    · have za : z=a := by simpa [G,zb,zc] using old
      rw [za,←orientation_cyclic a b c]; exact ori
    · exact (sec new).2.2
  have memA : a∈Q := mem_union_left _ (by simp [G])
  have memB : b∈Q := mem_union_left _ (by simp [G])
  have memC : c∈Q := mem_union_left _ (by simp [G])
  have cv : ConvexPosition Q := by
    intro x hx
    rcases mem_union.mp hx with old|new
    · have cases : x=a ∨ x=b ∨ x=c := by simpa [G] using old
      rcases cases with rfl|rfl|rfl
      · exact edge_vertex memA ab (orientationHeight x b) (by simp) (by simp)
          (fun z h za zb => by simpa using side₁ h za zb)
      · exact edge_vertex memB bc (orientationHeight x c) (by simp) (by simp)
          (fun z h zb zc => by simpa using side₂ h zb zc)
      · exact edge_vertex memC bc.symm (orientationHeight b x) (by simp) (by simp)
          (fun z h zc zb => by simpa using side₂ h zb zc)
    · exact inter_extremePoints_subset_extremePoints_of_subset hull
        ⟨subset_convexHull ℝ _ hx,outer x (ty new)⟩
  have dis : Disjoint G T := Finset.disjoint_left.mpr (fun x gx tx => by
    have e : x=a ∨ x=b ∨ x=c := by simpa [G] using gx
    rcases e with rfl|rfl|rfl
    · simpa using (sec tx).1
    · simpa using (sec tx).1
    · simpa using (sec tx).2.2)
  refine ⟨(card_union_of_disjoint dis).trans (congrArg (·+T.card) size),
    Finset.union_subset hole.1 (ty.trans yv),cv,Set.disjoint_left.mpr ?_⟩
  intro z zv zin
  have zh := interior_subset zin
  by_cases zy : z∈Y
  · exact extreme_outside_interior (outer z zy) (interior_mono hull zin)
  have side (a b : Pt) (pos : ∀x∈Q,x≠a → x≠b → 0<planarOrientation a b x) :
      0≤planarOrientation a b z := by
    apply hull_on_left _ zh
    intro x xq
    by_cases eq : x=a
    · simp [eq]
    by_cases eq' : x=b
    · simp [eq']
    exact (pos x xq eq eq').le
  have zz := Valtr.extra_mem.mpr ⟨zv,hull zh,zy⟩
  have triangle := (mem_triangle_iff_sides ori).mpr
    ⟨side a b (fun _ => side₁),side b c (fun _ => side₂),support _ zz⟩
  have vertex := points_in_hole_hull gp hole zv (by simpa using triangle)
  exact extreme_outside_interior (cv z (mem_union_left _ vertex)) zin

/-- The first case of the sector bound in Valtr, Lemma 2. Three outer
vertices in the open sector of an empty inner triangle give a six-hole. -/
theorem triangle_sector_hole {V Y : Finset Pt} (gp : GeneralPosition V)
    (yv : Y⊆V) (outer : ConvexPosition Y) {a b c : Pt}
    (ori : 0<planarOrientation a b c) (hole : IsHole V ({a,b,c}:Finset Pt))
    (inside : ({a,b,c}:Set Pt)⊆convexHull ℝ (Y:Set Pt))
    (support : ∀z∈Valtr.extra V Y,0≤planarOrientation c a z)
    (large : 3≤(Y.filter (·∈threeSector a b c)).card) :
    ∃H : Finset Pt,H.card=6 ∧ IsHole V H := by
  obtain ⟨T,sub,three⟩ := exists_subset_card_eq large
  obtain ⟨size,genuine⟩ := attach_sector_vertices gp yv outer ori hole inside support sub
  exact ⟨_,by simpa [three] using size,genuine⟩

end
end ConvexHoles.Hexagon
