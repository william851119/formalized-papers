import ConvexHoles.CriticalFanOrder

namespace ConvexHoles
open Set Finset
open scoped Classical
noncomputable section

/-- Removing an outer point exposes the old inner center. In coordinates in
which it is the strict minimum, the removed ray is in the opposite half-plane. -/
theorem critical_deleted_chart {A : Finset (Space 2)} {c e : Space 2} (ea : e∈A)
    (ca : c∈A) (ce : c≠e) (inner : c∉(convexHull ℝ (A : Set _)).extremePoints ℝ)
    (convex : ConvexPosition (A.erase e)) :
    ∃ E : Space 2 ≃ₗ[ℝ] Space 2, E e 0≤E c 0 ∧
      ∀ x∈(A.erase e).erase c,E c 0<E x 0 := by
  let S := (A.erase e).erase c
  have member : c∈A.erase e := mem_erase.mpr ⟨ce,ca⟩
  have notIn : c∉convexHull ℝ (S : Set (Space 2)) :=
    (extreme_iff_not_in_erase member).mp (convex c member)
  obtain ⟨f,t,low,high⟩ := geometric_hahn_banach_closed_point
    (convex_convexHull ℝ (S : Set (Space 2))) (S.finite_toSet.isClosed_convexHull ℝ) notIn
  have lt (x) (xs : x∈S) : f x<f c := (low x (subset_convexHull ℝ _ xs)).trans high
  have el : f c≤f e := by
    by_contra! bad
    apply inner
    apply vertex_of_strict_max A f.toLinearMap.toAffineMap ca
    intro x xa xc
    by_cases xe : x=e
    · exact xe ▸ bad
    · exact lt x (mem_erase.mpr ⟨xc,mem_erase.mpr ⟨xe,xa⟩⟩)
  have nonempty : S.Nonempty := by
    by_contra empty
    have only : ∀x∈A,x=c ∨ x=e := by
      intro x xa
      by_contra! no
      exact empty ⟨x,mem_erase.mpr ⟨no.1,mem_erase.mpr ⟨no.2,xa⟩⟩⟩
    have sub : A.erase c ⊆ {e} := by
      intro x hx
      exact mem_singleton.mpr ((only x (mem_erase.mp hx).2).resolve_left (mem_erase.mp hx).1)
    apply inner
    apply (extreme_iff_not_in_erase ca).mpr
    intro h
    have H := convexHull_mono (𝕜:=ℝ) (Finset.coe_subset.mpr sub) h
    simpa [ce] using H
  obtain ⟨x,xs⟩ := nonempty
  have nz : -f.toLinearMap≠0 := by
    intro z
    have zer : f.toLinearMap=0 := neg_eq_zero.mp z
    have a := lt x xs
    change f.toLinearMap x<f.toLinearMap c at a
    simp [zer] at a
  obtain ⟨E,coord⟩ := chart_of_functional (-f.toLinearMap) nz
  exact ⟨E,by simpa [coord] using el,fun y ys => by simpa [coord] using lt y ys⟩

theorem critical_wedge_forward (E : Space 2 ≃ₗ[ℝ] Space 2) {c a b x : Space 2}
    (ha : E c 0<E a 0) (hb : E c 0<E b 0) (inside : x∈planarWedge c a b) :
    x=c ∨ E c 0<E x 0 := by
  obtain ⟨r,s,hr,hs,eq⟩ := inside
  by_cases rz : r=0
  · by_cases sz : s=0
    · left; simpa [rz,sz] using eq
    · right
      have p := mul_pos (lt_of_le_of_ne hs (Ne.symm sz)) (sub_pos.mpr hb)
      rw [eq]
      simpa [rz,map_add,map_smul,map_sub,PiLp.add_apply,PiLp.smul_apply,PiLp.sub_apply,smul_eq_mul] using
        (show E c 0<E c 0+s*(E b 0-E c 0) by linarith)
  · right
    rw [eq]
    simp only [map_add,map_smul,map_sub,PiLp.add_apply,PiLp.smul_apply,PiLp.sub_apply,smul_eq_mul]
    linarith only [mul_pos (lt_of_le_of_ne hr (Ne.symm rz)) (sub_pos.mpr ha),
      mul_nonneg hs (sub_nonneg.mpr hb.le)]

end
end ConvexHoles
