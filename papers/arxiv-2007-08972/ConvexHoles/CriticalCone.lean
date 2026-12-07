import ConvexHoles.CriticalInner
import ConvexHoles.SignatureWedges

namespace ConvexHoles
open Finset
open scoped Classical
noncomputable section

/-- When p is strictly above ab and in the triangle abq, the direction
from p to q belongs to the sector opposite the two rays towards a and b. -/
private theorem opposite_of_triangle {a b p q : Space 2} (pos : 0<planarOrientation a b p)
    (tri : p∈convexHull ℝ ({a,b,q}:Set _)) :
    q∈planarWedge p (p+(p-a)) (p+(p-b)) := by
  have positive : 0<planarOrientation a b q := by
    by_contra! bad
    have closed : ∀x∈({a,b,q}:Set _),0≤planarOrientation b a x := by
      intro x hx
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx
      rcases hx with ha|hb|hq
      · simp [ha]
      · simp [hb]
      · rw [hq,←orientation_cyclic q b a,orientation_swap q a b,orientation_cyclic q a b]
        linarith
    have opp := hull_on_left closed tri
    rw [←orientation_cyclic p b a,orientation_swap p a b,orientation_cyclic p a b] at opp
    linarith
  obtain ⟨_,h₂,h₃⟩ := (mem_triangle_iff_sides positive).mp tri
  have orient : planarOrientation p (p+(p-a)) (p+(p-b))=planarOrientation a b p := by
    simp only [planarOrientation,PiLp.add_apply,PiLp.sub_apply]; ring
  have first : planarOrientation p (p+(p-a)) q=planarOrientation q a p := by
    simp only [planarOrientation,PiLp.add_apply,PiLp.sub_apply]; ring
  have second : planarOrientation p q (p+(p-b))=planarOrientation b q p := by
    simp only [planarOrientation,PiLp.add_apply,PiLp.sub_apply]; ring
  apply (mem_wedge_iff_sides (show 0<planarOrientation p (p+(p-a)) (p+(p-b)) by rwa [orient])).mpr
  exact ⟨h₃.trans_eq first.symm,h₂.trans_eq second.symm⟩

/-- Aichholzer et al., Lemma 19(ii), location of every remaining A point
in the convex sector bounded by the extensions of the two rays through
the outer vertices. The unique inner point is the apex of this sector. -/
theorem critical_opposite_cone {A B : Finset (Space 2)} {a b p q : Space 2}
    (gp : GeneralPosition (A∪B)) (size : 4≤A.card) (crit : CriticalSplit A B)
    (dis : Disjoint A B) (nb : ¬ConvexPosition B) (ab : a≠b) (edge : outerIn A B={a,b})
    (pa : p∈A) (inside : p∈convexHull ℝ (A.erase p:Set _))
    (qa : q∈A) (qa' : q≠a) (qb' : q≠b) :
    q∈planarWedge p (p+(p-a)) (p+(p-b)) := by
  by_cases apex : q=p
  · subst q
    exact (wedge_vertices ..).1
  have po := inside_not_outer (B:=B) pa inside
  have ao : a∈outerIn A B := by simp [edge]
  have bo : b∈outerIn A B := by simp [edge]
  have two : (outerIn A B).card=2 := by simp [edge,ab]
  have qo : q∉outerIn A B := by simp [edge,qa',qb']
  have h := critical_triangle_at gp size crit dis nb two pa inside (mem_erase.mpr ⟨apex,qa⟩) qo
  rw [edge] at h
  have tri : p∈convexHull ℝ ({a,b,q}:Set _) := by
    have perm : ({q,a,b}:Set _)={a,b,q} := by
      ext x
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
      tauto
    simpa only [coe_insert,coe_singleton,perm] using h
  have nz := orientation_nonzero (generalPosition_subset gp Finset.subset_union_left)
    (mem_filter.mp ao).1 (mem_filter.mp bo).1 pa ab (fun e => po (e ▸ ao)) (fun e => po (e ▸ bo))
  rcases lt_or_gt_of_ne nz with neg|pos
  · rw [wedge_swap]
    have rev : 0<planarOrientation b a p := by
      rw [←orientation_cyclic p b a,orientation_swap p a b,orientation_cyclic p a b]; linarith
    exact opposite_of_triangle rev (by simpa only [Set.insert_comm b a] using tri)
  · exact opposite_of_triangle pos tri

end
end ConvexHoles
