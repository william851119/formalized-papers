import ConvexHoles.CriticalOuter
import ConvexHoles.ValtrShell

namespace ConvexHoles
open Finset
open scoped Classical
noncomputable section

variable {A B : Finset (Space 2)}

/-- When the side has two outer vertices, every triangle supporting an
inner point contains both. Any other side point can serve as the third vertex. -/
theorem critical_triangle_at {p q : Space 2} (gp : GeneralPosition (A∪B))
    (size : 4≤A.card) (crit : CriticalSplit A B) (dis : Disjoint A B) (nb : ¬ConvexPosition B)
    (two : (outerIn A B).card=2) (pa : p∈A) (inner : p∈convexHull ℝ (A.erase p:Set _))
    (other : q∈A.erase p) (qo : q∉outerIn A B) :
    p∈convexHull ℝ (↑(insert q (outerIn A B)):Set _) := by
  obtain ⟨a,ap,b,bp,c,cp,_,_,_,_,ab,bc,ca⟩ :=
    triangle_at_inner_point (generalPosition_subset gp Finset.subset_union_left) size pa inner
  simp only [tripleSign,decide_eq_true_eq] at ab bc ca
  have replace (u v : Space 2) (up : u∈A.erase p) (vp : v∈A.erase p)
      (tri : p∈convexHull ℝ ({u,v,q}:Set _)) :
      p∈convexHull ℝ (↑(insert q (outerIn A B)):Set _) := by
    have sub : ({u,v,q}:Finset _)⊆A.erase p :=
      insert_subset up (insert_subset vp (singleton_subset_iff.mpr other))
    have contain := critical_vertices_subset crit dis nb pa sub (by simpa using tri)
    have pair : outerIn A B ⊆ {u,v} := by
      intro x hx
      have := contain hx
      simp only [mem_insert,mem_singleton] at this ⊢
      exact this.elim Or.inl (fun h => h.elim Or.inr (fun e => (qo (e ▸ hx)).elim))
    have bound : ({u,v}:Finset _).card≤2 := (card_insert_le ..).trans (by simp)
    have eq := eq_of_subset_of_card_le pair (bound.trans two.ge)
    rw [eq]
    have perm : ({u,v,q}:Set _)={q,u,v} := by
      ext x
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
      tauto
    simpa only [Finset.coe_insert,Finset.coe_singleton,perm] using tri
  rcases triangle_replacement q ab bc ca with h|h|h
  · exact replace a b ap bp h
  · exact replace b c bp cp h
  · exact replace c a cp ap h

theorem inside_not_outer {p : Space 2} (pa : p∈A) (inside : p∈convexHull ℝ (A.erase p:Set _)) :
    p∉outerIn A B := by
  intro h
  apply (extreme_iff_not_in_erase (mem_union_left B pa)).mp (mem_filter.mp h).2
  apply convexHull_mono (𝕜:=ℝ) _ inside
  intro y hy
  obtain ⟨yp,ya⟩ := mem_erase.mp hy
  exact mem_erase.mpr ⟨yp,mem_union_left B ya⟩

/-- Aichholzer et al., Lemma 19(ii). A critical side with precisely two
outer vertices has a unique inner point. -/
theorem critical_unique_inner (gp : GeneralPosition (A∪B)) (size : 4≤A.card)
    (crit : CriticalSplit A B) (dis : Disjoint A B) (na : ¬ConvexPosition A) (nb : ¬ConvexPosition B)
    (two : (outerIn A B).card=2) :
    ∃! p : Space 2,p∈A ∧ p∈convexHull ℝ (A.erase p:Set _) := by
  unfold ConvexPosition at na
  push_neg at na
  obtain ⟨p,pa,h⟩ := na
  have inside : p∈convexHull ℝ (A.erase p:Set _) := by
    by_contra outside
    exact h ((extreme_iff_not_in_erase pa).mpr outside)
  refine ⟨p,⟨pa,inside⟩,?_⟩
  rintro q ⟨qa,insideQ⟩
  by_contra different
  let O := outerIn A B
  have po : p∉O := inside_not_outer pa inside
  have qo : q∉O := inside_not_outer qa insideQ
  have pHull := critical_triangle_at gp size crit dis nb two pa inside (mem_erase.mpr ⟨different,qa⟩) qo
  have qHull := critical_triangle_at gp size crit dis nb two qa insideQ (mem_erase.mpr ⟨Ne.symm different,pa⟩) po
  have incl : convexHull ℝ ((insert p O : Finset _) : Set (Space 2)) ⊆
      convexHull ℝ ((insert q O : Finset _) : Set (Space 2)) := by
    apply convexHull_min _ (convex_convexHull ..)
    intro x hx
    exact (mem_insert.mp hx).elim (fun e => e ▸ pHull) (fun o => subset_convexHull ℝ _ (mem_insert_of_mem o))
  have oA : O⊆A := filter_subset ..
  have bound : (insert q O).card≤2+1 := (card_insert_le ..).trans (by change (outerIn A B).card+1≤2+1; omega)
  have cv := Valtr.small_convex_position (generalPosition_subset gp Finset.subset_union_left)
    (insert_subset qa oA) bound
  have ext := cv q (mem_insert_self ..)
  have vertex := extremePoints_convexHull_subset
    (inter_extremePoints_subset_extremePoints_of_subset incl ⟨qHull,ext⟩)
  exact (mem_insert.mp vertex).elim different qo

end
end ConvexHoles
