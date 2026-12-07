import ConvexHoles.HoleExtension
import ConvexHoles.SignatureFourteen

namespace ConvexHoles
open Finset Set
open scoped Classical
noncomputable section

/-- Removing one vertex from a hole in a restricted set gives a hole in the
original set if the remaining convex hull stays inside the restriction. -/
theorem erase_restricted_hole {V H : Finset (Space 2)} {W : Set (Space 2)}
    (hole : IsHole (V.filter (·∈W)) H) (x : Space 2)
    (stay : convexHull ℝ ((H.erase x : Finset (Space 2)) : Set _) ⊆ W) :
    IsHole V (H.erase x) := by
  have sub : H.erase x⊆H := erase_subset ..
  have hull := convexHull_mono (𝕜:=ℝ) (Finset.coe_subset.mpr sub)
  refine ⟨sub.trans (hole.1.trans (filter_subset ..)),?_,Set.disjoint_left.mpr ?_⟩
  · intro p hp
    exact inter_extremePoints_subset_extremePoints_of_subset hull
      ⟨subset_convexHull ℝ _ hp,hole.2.1 p (sub hp)⟩
  · intro p pv inside
    have pw := stay (interior_subset inside)
    exact Set.disjoint_left.mp hole.2.2 (mem_filter.mpr ⟨pv,pw⟩) (interior_mono hull inside)

/-- The replacement step of Lemma 8. The four retained vertices span a
hull in the restriction. If they are all right points, every ambient
right point in the original five-vertex hull also lies in the restriction. -/
theorem reflex_apex_replacement {A B H : Finset (Space 2)} (gp : GeneralPosition (A∪B))
    (W : Set (Space 2)) (localHole : H∈dividedHoles (A.filter (·∈W)) (B.filter (·∈W)))
    {x : Space 2} (xh : x∈H) (xa : x∈A) (dis : Disjoint A B)
    (stay : convexHull ℝ ((H.erase x : Finset (Space 2)) : Set _) ⊆ W)
    (right : ¬((H.erase x)∩A).Nonempty → ∀ z∈B,z∈convexHull ℝ (H : Set _) → z∈W) :
    (dividedHoles A B).Nonempty := by
  let V := A∪B
  let Q := H.erase x
  obtain ⟨h,_,rightHit⟩ := mem_filter.mp localHole
  obtain ⟨five,hole⟩ := mem_holes.mp h
  have un : A.filter (·∈W) ∪ B.filter (·∈W)=V.filter (·∈W) := by simp [V,Finset.filter_union]
  rw [un] at hole
  have original : IsHole V Q := erase_restricted_hole hole x stay
  have recov : insert x Q=H := insert_erase xh
  obtain ⟨z,zv,zq,new,zh⟩ := extend_hole gp original (mem_union_left B xa) (by simp [Q])
    (recov.symm ▸ hole.2.1)
  obtain ⟨b,bm⟩ := rightHit
  obtain ⟨bH,bS⟩ := mem_inter.mp bm
  have bB := (mem_filter.mp bS).1
  have bx : b≠x := fun e => Finset.disjoint_left.mp dis xa (e ▸ bB)
  have qb : b∈Q := mem_erase.mpr ⟨bx,bH⟩
  have left : ((insert z Q)∩A).Nonempty := by
    by_cases qa : (Q∩A).Nonempty
    · obtain ⟨a,ha⟩ := qa
      exact ⟨a,mem_inter.mpr ⟨mem_insert_of_mem (mem_inter.mp ha).1,(mem_inter.mp ha).2⟩⟩
    · have za : z∈A := by
        rcases mem_union.mp zv with za|zb
        · exact za
        rw [recov] at zh
        have zw := right qa z zb zh
        have hgp : GeneralPosition (V.filter (·∈W)) := generalPosition_subset gp (filter_subset ..)
        have zH := points_in_hole_hull hgp hole (mem_filter.mpr ⟨zv,zw⟩) zh
        by_cases eq : z=x
        · simpa [eq] using xa
        · exact (zq (mem_erase.mpr ⟨eq,zH⟩)).elim
      exact ⟨z,mem_inter.mpr ⟨mem_insert_self ..,za⟩⟩
  refine ⟨insert z Q,mem_filter.mpr ⟨mem_holes.mpr ⟨?_,new⟩,left,b,mem_inter.mpr ⟨mem_insert_of_mem qb,bB⟩⟩⟩
  dsimp [Q] at zq ⊢
  rw [card_insert_of_notMem zq,card_erase_of_mem xh,five]

end
end ConvexHoles
