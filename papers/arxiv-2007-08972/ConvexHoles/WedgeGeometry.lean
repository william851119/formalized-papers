import ConvexHoles.PentagonIslands
import ConvexHoles.CrossingHole

namespace ConvexHoles
open Finset Set
open scoped Classical
noncomputable section

/-- The closed convex angular sector based at c with boundary rays through u and v. -/
def planarWedge (c u v : Space 2) : Set (Space 2) :=
  {x | ∃ r s : ℝ, 0≤r ∧ 0≤s ∧ x=c+r • (u-c)+s • (v-c)}

theorem convex_planarWedge (c u v : Space 2) : Convex ℝ (planarWedge c u v) := by
  intro x hx y hy a b ha hb sum
  obtain ⟨r,s,hr,hs,rfl⟩ := hx
  obtain ⟨t,l,ht,hl,rfl⟩ := hy
  refine ⟨a*r+b*t,a*s+b*l,by positivity,by positivity,?_⟩
  have e : b=1-a := by linarith
  subst b
  module

theorem wedge_vertices (c u v : Space 2) :
    c∈planarWedge c u v ∧ u∈planarWedge c u v ∧ v∈planarWedge c u v := by
  refine ⟨⟨0,0,le_rfl,le_rfl,by simp⟩,⟨1,0,zero_le_one,le_rfl,by simp⟩,
    ⟨0,1,le_rfl,zero_le_one,by simp⟩⟩

/-- Convex case of the wedge restriction lemma: divided holes of the restricted
point set are actual divided holes of the original set. -/
theorem divided_holes_convex_restriction (A B : Finset (Space 2)) (W : Set (Space 2))
    (conv : Convex ℝ W) :
    dividedHoles (A.filter (·∈W)) (B.filter (·∈W)) ⊆ dividedHoles A B := by
  intro H h
  obtain ⟨hole,a,b⟩ := mem_filter.mp h
  obtain ⟨five,sub,cv,empty⟩ := mem_holes.mp hole
  have w : (H : Set _) ⊆ W := by
    intro x hx
    exact (mem_union.mp (sub hx)).elim (fun z => (mem_filter.mp z).2) (fun z => (mem_filter.mp z).2)
  have hs : H⊆A∪B := fun x hx => (mem_union.mp (sub hx)).elim
    (fun h => mem_union_left _ (mem_filter.mp h).1) (fun h => mem_union_right _ (mem_filter.mp h).1)
  have lift {D : Finset (Space 2)} (h : (H∩D.filter (·∈W)).Nonempty) : (H∩D).Nonempty := by
    obtain ⟨x,hx⟩ := h
    exact ⟨x,mem_inter.mpr ⟨(mem_inter.mp hx).1,(mem_filter.mp (mem_inter.mp hx).2).1⟩⟩
  refine mem_filter.mpr ⟨mem_holes.mpr ⟨five,hs,cv,Set.disjoint_left.mpr ?_⟩,lift a,lift b⟩
  intro x hx inside
  have xw := convexHull_min w conv (interior_subset inside)
  apply Set.disjoint_left.mp empty _ inside
  exact (mem_union.mp hx).elim (fun h => mem_union_left _ (mem_filter.mpr ⟨h,xw⟩))
    (fun h => mem_union_right _ (mem_filter.mpr ⟨h,xw⟩))

private theorem affine_wedge_coordinates (f : Space 2 →ᵃ[ℝ] ℝ) (c u v : Space 2) (r s : ℝ) :
    f (c+r • (u-c)+s • (v-c)) = f c+r*(f u-f c)+s*(f v-f c) := by
  have hu : f.linear (u-c)=f u-f c := f.linearMap_vsub u c
  have hv : f.linear (v-c)=f v-f c := f.linearMap_vsub v c
  have eq := f.map_vadd c (r • (u-c)+s • (v-c))
  simpa [vadd_eq_add,map_add,hu,hv,smul_eq_mul,add_comm,add_left_comm,add_assoc] using eq

/-- Aichholzer et al., Observation 9. The first opposite-color point in an
actual empty boundary sector gives a four-hole in the full configuration. -/
theorem leftmost_wedge_quadrilateral {A B : Finset (Space 2)} (gp : GeneralPosition (A∪B))
    (h : Space 2 →ᵃ[ℝ] ℝ) (apart : ∀ x∈A,∀ y∈B,h x<h y)
    {c u v b : Space 2} (hc : c∈A) (hu : u∈A) (hv : v∈A) (hb : b∈B)
    (cu : c≠u) (cv : c≠v) (uv : u≠v)
    (adjacent : ∀ x∈A, x∈planarWedge c u v → x=c ∨ x=u ∨ x=v)
    (bw : b∈planarWedge c u v) (first : ∀ y∈B, y∈planarWedge c u v → h b≤h y) :
    ({c,u,v,b} : Finset _)∈holes (A∪B) 4 := by
  let Q : Finset (Space 2) := {c,u,v,b}
  have C := Finset.mem_union_left B hc
  have U := Finset.mem_union_left B hu
  have V := Finset.mem_union_left B hv
  have B' := Finset.mem_union_right A hb
  have cb : c≠b := fun eq => (apart c hc b hb).ne (congrArg h eq)
  have ub : u≠b := fun eq => (apart u hu b hb).ne (congrArg h eq)
  have vb : v≠b := fun eq => (apart v hv b hb).ne (congrArg h eq)
  obtain ⟨α,ac,av,au,an⟩ := planar_height gp C V U cv cu.symm uv
  obtain ⟨β,bc,bu,bv,bn⟩ := planar_height gp C U V cu cv.symm uv.symm
  obtain ⟨r,s,hr,hs,eq⟩ := bw
  have αb : α b = r := by rw [eq,affine_wedge_coordinates,ac,av,au]; ring
  have βb : β b = s := by rw [eq,affine_wedge_coordinates,bc,bu,bv]; ring
  have rp : 0<r := lt_of_le_of_ne hr (fun hh => (an b B' (αb.trans hh.symm)).elim cb.symm vb.symm)
  have sp : 0<s := lt_of_le_of_ne hs (fun hh => (bn b B' (βb.trans hh.symm)).elim cb.symm ub.symm)
  let g : Space 2 →ᵃ[ℝ] ℝ := s • α - r • β
  have gu : g u=s := by simp [g,au,bu]
  have gv : g v= -r := by simp [g,av,bv]
  have gc : g c=0 := by simp [g,ac,bc]
  have gb : g b=0 := by simp [g,αb,βb,mul_comm]
  have convex : ConvexPosition Q := by
    intro x hx
    simp only [Q,Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl|rfl|rfl|rfl
    · apply vertex_of_strict_max Q (-(α+β)) (by simp [Q])
      intro y hy ne
      simp only [Q,Finset.mem_insert,Finset.mem_singleton] at hy
      rcases hy with h'|h'|h'|h' <;> subst y
      · exact (ne rfl).elim
      · simp [au,bu,ac,bc]
      · simp [av,bv,ac,bc]
      · change -(α b+β b)< -(α _+β _)
        rw [αb,βb,ac,bc]; linarith
    · apply vertex_of_strict_max Q g (by simp [Q])
      intro y hy ne
      simp only [Q,Finset.mem_insert,Finset.mem_singleton] at hy
      rcases hy with h'|h'|h'|h' <;> subst y
      · rwa [gc,gu]
      · exact (ne rfl).elim
      · rw [gv,gu]; linarith
      · rwa [gb,gu]
    · apply vertex_of_strict_max Q (-g) (by simp [Q])
      intro y hy ne
      simp only [Q,Finset.mem_insert,Finset.mem_singleton] at hy
      rcases hy with h'|h'|h'|h' <;> subst y
      · change -g c< -g _
        rw [gc,gv]; linarith
      · change -g u< -g _
        rw [gu,gv]; linarith
      · exact (ne rfl).elim
      · change -g b< -g _
        rw [gb,gv]; linarith
    · apply vertex_of_strict_max Q h (by simp [Q])
      intro y hy ne
      simp only [Q,Finset.mem_insert,Finset.mem_singleton] at hy
      rcases hy with rfl|rfl|rfl|rfl
      exacts [apart _ hc _ hb,apart _ hu _ hb,apart _ hv _ hb,False.elim (ne rfl)]
  have sub : Q ⊆ A∪B := by
    intro y hy
    simp only [Q,Finset.mem_insert,Finset.mem_singleton] at hy
    rcases hy with rfl|rfl|rfl|rfl
    exacts [C,U,V,B']
  have qW : (Q:Set _)⊆planarWedge c u v := by
    intro x hx
    simp only [Q,coe_insert,coe_singleton,Set.mem_insert_iff,Set.mem_singleton_iff] at hx
    rcases hx with rfl|rfl|rfl|rfl
    exacts [(wedge_vertices ..).1,(wedge_vertices ..).2.1,(wedge_vertices ..).2.2,⟨r,s,hr,hs,eq⟩]
  have W := convexHull_min qW (convex_planarWedge c u v)
  have cap : convexHull ℝ (Q:Set _) ⊆ h ⁻¹' Iic (h b) := by
    apply convexHull_min _ (Convex.affine_preimage h (convex_Iic _))
    intro x hx
    simp only [Q,coe_insert,coe_singleton,Set.mem_insert_iff,Set.mem_singleton_iff] at hx
    change h x≤h b
    rcases hx with rfl|rfl|rfl|rfl
    exacts [(apart _ hc b hb).le,(apart _ hu b hb).le,(apart _ hv b hb).le,le_rfl]
  have op : IsOpenMap h := by
    apply h.isOpenMap h.continuous_of_finiteDimensional
    intro z
    have diff := sub_ne_zero.mpr (apart c hc b hb).ne.symm
    refine ⟨AffineMap.lineMap c b ((z-h c)/(h b-h c)),?_⟩
    rw [h.apply_lineMap,AffineMap.lineMap_apply_ring]
    field_simp
    ring
  refine mem_holes.mpr ⟨by simp [cu,cv,cb,uv,ub,vb],sub,convex,Set.disjoint_left.mpr ?_⟩
  intro x xv inside
  have xw := W (interior_subset inside)
  rcases mem_union.mp xv with xa|xb
  · rcases adjacent x xa xw with rfl|rfl|rfl <;> exact extreme_outside_interior (convex _ (by simp [Q])) inside
  · have strict := op.interior_preimage_subset_preimage_interior (interior_mono cap inside)
    rw [interior_Iic] at strict
    exact (first x xb xw).not_gt strict

end
end ConvexHoles
