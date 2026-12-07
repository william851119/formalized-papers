import ConvexHoles.CriticalInner
import ConvexHoles.CriticalEdge
import ConvexHoles.SignatureWedges

namespace ConvexHoles
open Finset Set
open scoped Classical
noncomputable section

/-- A triangle containing a noncollinear fourth point has all strict
counterclockwise side tests once the first edge has been oriented. -/
private theorem triangle_from_known_side {D : Finset (Space 2)} (gp : GeneralPosition D)
    {p u v b : Space 2} (pd : p∈D) (ud : u∈D) (vd : v∈D) (bd : b∈D)
    (bp : b≠p) (bu : b≠u) (bv : b≠v) (side : 0<planarOrientation p u v)
    (tri : p∈convexHull ℝ ({u,v,b}:Set _)) : InTriangleCertificate tripleSign p u v b := by
  have uvp : 0<planarOrientation u v p := by rwa [←orientation_cyclic p u v]
  have pu : p≠u := by rintro rfl; simp [planarOrientation] at side
  have pv : p≠v := by rintro rfl; simp at side
  have vbp := orientation_nonzero gp vd bd pd bv.symm pv.symm bp
  have bup := orientation_nonzero gp bd ud pd bu bp pu.symm
  have ori : 0<planarOrientation u v b := by
    by_contra! bad
    let H := orientationHeight u v
    have le : ({u,v,b}:Set _) ⊆ H ⁻¹' Iic 0 := by
      intro x hx
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx
      rcases hx with rfl|rfl|rfl <;> simpa [H] using (by first | exact bad | simp : planarOrientation _ _ _≤0)
    have fail : H p≤0 := convexHull_min le (Convex.affine_preimage _ (convex_Iic _)) tri
    exact uvp.not_ge (by simpa [H] using fail)
  obtain ⟨h₁,h₂,h₃⟩ := (mem_triangle_iff_sides ori).mp tri
  simp only [InTriangleCertificate,tripleSign,decide_eq_true_eq]
  exact ⟨ori,uvp,h₂.lt_of_ne vbp.symm,h₃.lt_of_ne bup.symm⟩

/-- If four points on the side with two outer vertices fail to be convex,
they contain both outer vertices and the inner witness. Every further point
on that side gives a triangle through the same witness. -/
theorem critical_core_witness {A B S : Finset (Space 2)} (gp : GeneralPosition (B∪A))
    (crit : CriticalSplit B A) (dis : Disjoint B A) (na : ¬ConvexPosition A)
    (two : (outerIn B A).card=2) (sb : S⊆B) (size : 4≤S.card)
    (h : Space 2 →ᵃ[ℝ] ℝ) (sep : ∀b∈B,∀a∈A,h b<h a) :
    ConvexPosition S ∨ ∃p∈S,∃u∈S,∃v∈S,p≠u ∧ p≠v ∧ u≠v ∧
      tripleSign p u v=true ∧
      (∀b∈B,b≠p → b≠u → b≠v → InTriangleCertificate tripleSign p u v b) ∧
      ∀a∈A,¬(tripleSign p u a=true ∧ tripleSign p a v=true) := by
  classical
  by_cases cv : ConvexPosition S
  · exact Or.inl cv
  right
  have gpB := generalPosition_subset gp (Finset.subset_union_left (s₁:=B) (s₂:=A))
  obtain ⟨p,ps,x,xs,y,ys,z,zs,_,_,_,ccw,l,m,r⟩ :=
    (nonconvex_triangle_iff (generalPosition_subset gpB sb) size).mp cv
  simp only [tripleSign,decide_eq_true_eq] at ccw l m r
  let T : Finset (Space 2) := {x,y,z}
  have st : T⊆S.erase p := insert_subset xs (insert_subset ys (singleton_subset_iff.mpr zs))
  have bt : T⊆B.erase p := st.trans (erase_subset_erase p sb)
  have tri : p∈convexHull ℝ (T:Set _) := by
    simpa [T] using (mem_triangle_iff_sides ccw).mpr ⟨l.le,m.le,r.le⟩
  have outerS := (critical_vertices_subset crit dis na (sb ps) bt tri).trans (st.trans (erase_subset p S))
  have inner := convexHull_mono (𝕜:=ℝ) (Finset.coe_subset.mpr bt) tri
  have po := inside_not_outer (B:=A) (sb ps) inner
  obtain ⟨a,b,ab,edge⟩ := Finset.card_eq_two.mp two
  have orient {u v : Space 2} (edge : outerIn B A={u,v}) (diff : u≠v)
      (ori : 0<planarOrientation p u v) : ∃u∈S,∃v∈S,p≠u ∧ p≠v ∧ u≠v ∧
        tripleSign p u v=true ∧ (∀b∈B,b≠p → b≠u → b≠v → InTriangleCertificate tripleSign p u v b) ∧
        ∀a∈A,¬(tripleSign p u a=true ∧ tripleSign p a v=true) := by
    have ou : u∈outerIn B A := by simp [edge]
    have ov : v∈outerIn B A := by simp [edge]
    have pu : p≠u := fun eq=>po (eq ▸ ou)
    have pv : p≠v := fun eq=>po (eq ▸ ov)
    have bu := (mem_filter.mp ou).1
    have bv := (mem_filter.mp ov).1
    refine ⟨u,outerS ou,v,outerS ov,pu,pv,diff,by simpa [tripleSign] using ori,?_,?_⟩
    · intro q qb qp qu qv
      have qo : q∉outerIn B A := by simp [edge,qu,qv]
      have t := critical_triangle_at gp (size.trans (Finset.card_le_card sb)) crit dis na two
        (sb ps) inner (mem_erase.mpr ⟨qp,qb⟩) qo
      apply triangle_from_known_side gpB (sb ps) bu bv qb qp qu qv ori
      rw [edge] at t
      have eq : ({q,u,v}:Set (Space 2))={u,v,q} := by
        ext point
        simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
        tauto
      simpa only [Finset.coe_insert,Finset.coe_singleton,eq] using t
    · have only : ∀x∈B,x∈(convexHull ℝ ((B∪A:Finset _):Set _)).extremePoints ℝ → x=u ∨ x=v := by
        intro x xb xe
        have xo : x∈outerIn B A := mem_filter.mpr ⟨xb,xe⟩
        simpa [edge] using xo
      have empty := critical_edge_wedge gp h sep bu bv (sb ps) diff pu.symm pv.symm
        (mem_filter.mp ou).2 (mem_filter.mp ov).2 only
      intro a aa signs
      have wedge := (mem_wedge_iff_sides ori).mpr (show 0≤planarOrientation p u a ∧ 0≤planarOrientation p a v by
        simp only [tripleSign,decide_eq_true_eq] at signs
        exact ⟨signs.1.le,signs.2.le⟩)
      exact Set.disjoint_left.mp empty wedge aa
  have oa : a∈outerIn B A := by simp [edge]
  have ob : b∈outerIn B A := by simp [edge]
  have pn := orientation_nonzero gpB (sb ps) (mem_filter.mp oa).1 (mem_filter.mp ob).1
    (fun eq=>po (eq ▸ oa)) (fun eq=>po (eq ▸ ob)) ab
  rcases lt_or_gt_of_ne pn with neg|pos
  · exact ⟨p,ps,orient (by rw [edge,Finset.pair_comm]) ab.symm (by rw [orientation_swap]; linarith)⟩
  · exact ⟨p,ps,orient edge ab pos⟩

end
end ConvexHoles
