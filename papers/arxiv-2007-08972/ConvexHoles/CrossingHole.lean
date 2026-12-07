import ConvexHoles.PlanarHeight
import ConvexHoles.PerspectiveHull

namespace ConvexHoles
open Finset Set
open scoped Classical
noncomputable section

theorem vertex_of_strict_max (A : Finset (Space 2)) (f : Space 2 →ᵃ[ℝ] ℝ)
    {x : Space 2} (hx : x∈A) (strict : ∀ y∈A, y≠x → f y<f x) :
    x∈(convexHull ℝ (A:Set _)).extremePoints ℝ := by
  apply (extreme_iff_not_in_erase hx).mpr
  have sub : convexHull ℝ (A.erase x:Set _) ⊆ f ⁻¹' Iio (f x) :=
    convexHull_min (fun y hy => strict y (mem_erase.mp hy).2 (mem_erase.mp hy).1)
      (Convex.affine_preimage f (convex_Iio _))
  exact fun bad => lt_irrefl (f x) (sub bad)

private theorem inside_slab (f : Space 2 →ᵃ[ℝ] ℝ) (op : IsOpenMap f)
    (A : Finset (Space 2)) {r s : ℝ} (bounds : ∀ x∈A, f x∈Icc r s) {x : Space 2}
    (inside : x∈convInterior (A:Set _)) : f x∈Ioo r s := by
  have sub : convexHull ℝ (A:Set _) ⊆ f ⁻¹' Icc r s :=
    convexHull_min bounds (Convex.affine_preimage f (convex_Icc ..))
  have h := op.interior_preimage_subset_preimage_interior (interior_mono sub inside)
  simpa only [interior_Icc,Set.mem_preimage] using h

/-- The nearest points above and below the pivot segment, chosen inside the original
quadrilateral, make an empty convex quadrilateral containing p and q (Bárány–Füredi, Lemma 11.1). -/
theorem crossing_hole {V : Finset (Space 2)} (gp : GeneralPosition V) {p q a b : Space 2}
    (hp : p∈V) (hq : q∈V) (ha : a∈V) (hb : b∈V) (pq : p≠q) (ab : a≠b)
    (dis : Disjoint ({p,q} : Finset _) {a,b}) (cross : (openSegment ℝ p q ∩ openSegment ℝ a b).Nonempty) :
    ∃ A∈holes V 4, p∈A ∧ q∈A := by
  have pa : p≠a := fun h => Finset.disjoint_left.mp dis (show p∈({p,q}:Finset _) by simp) (by simp [h])
  have qa : q≠a := fun h => Finset.disjoint_left.mp dis (show q∈({p,q}:Finset _) by simp) (by simp [h])
  have pb : p≠b := fun h => Finset.disjoint_left.mp dis (show p∈({p,q}:Finset _) by simp) (by simp [h])
  obtain ⟨f,fp,fq,fa,fz⟩ := planar_height gp hp hq ha pq pa.symm qa.symm
  obtain ⟨g,ga,gb,gp1,_⟩ := planar_height gp ha hb hp ab pa pb
  obtain ⟨z,⟨α,β,αp,βp,one,pqz⟩,⟨γ,δ,γp,δp,one',abz⟩⟩ := cross
  have hf := congrArg f (pqz.trans abz.symm)
  have hg := congrArg g (pqz.trans abz.symm)
  rw [affine_mix f one,affine_mix f one',fp,fq,fa] at hf
  rw [affine_mix g one,affine_mix g one',ga,gb,gp1] at hg
  have fb : f b<0 := by by_contra! hn; nlinarith [mul_nonneg δp.le hn]
  have gq : g q<0 := by by_contra! hn; nlinarith [mul_nonneg βp.le hn]
  let Q : Finset (Space 2) := {p,q,a,b}
  let C : Set (Space 2) := convexHull ℝ (Q:Set (Space 2))
  have inQ : ∀ x∈Q, x=p ∨ x=q ∨ x=a ∨ x=b := by simp [Q]
  have pe : p∈C.extremePoints ℝ := by
    apply vertex_of_strict_max Q g (by simp [Q])
    intro y hy ne
    rcases inQ y hy with rfl|rfl|rfl|rfl <;> first | contradiction | linarith
  have qe : q∈C.extremePoints ℝ := by
    apply vertex_of_strict_max Q (-g) (by simp [Q])
    intro y hy ne
    change -(g y) < -(g q)
    rcases inQ y hy with rfl|rfl|rfl|rfl <;> first | contradiction | linarith
  let above := V.filter (fun y => y∈C ∧ 0<f y)
  let below := V.filter (fun y => y∈C ∧ f y<0)
  have av : a∈above := mem_filter.mpr ⟨ha,subset_convexHull ℝ _ (by simp [Q]),by linarith⟩
  have bv : b∈below := mem_filter.mpr ⟨hb,subset_convexHull ℝ _ (by simp [Q]),fb⟩
  obtain ⟨u,hu,minimal⟩ := above.exists_min_image f ⟨a,av⟩
  obtain ⟨v,hv,maximal⟩ := below.exists_max_image f ⟨b,bv⟩
  obtain ⟨uv,uc,fu⟩ := mem_filter.mp hu
  obtain ⟨vv,vc,fv⟩ := mem_filter.mp hv
  have up : u≠p := fun e => by rw [e,fp] at fu; exact lt_irrefl _ fu
  have uq : u≠q := fun e => by rw [e,fq] at fu; exact lt_irrefl _ fu
  have vp : v≠p := fun e => by rw [e,fp] at fv; exact lt_irrefl _ fv
  have vq : v≠q := fun e => by rw [e,fq] at fv; exact lt_irrefl _ fv
  have vu : v≠u := fun e => by rw [e] at fv; exact asymm fv fu
  let A : Finset (Space 2) := {p,q,u,v}
  have inA : ∀ x∈A, x=p ∨ x=q ∨ x=u ∨ x=v := by simp [A]
  have ph : p∈A := by simp [A]
  have qh : q∈A := by simp [A]
  have AC : convexHull ℝ (A:Set _)⊆C := by
    apply convexHull_min _ (convex_convexHull ..)
    intro x hx
    rcases inA x hx with rfl|rfl|rfl|rfl
    · exact pe.1
    · exact qe.1
    · exact uc
    · exact vc
  refine ⟨A,mem_holes.mpr ⟨?_,?_,?_,?_⟩,ph,qh⟩
  · simp [A,pq,up.symm,uq.symm,vp.symm,vq.symm,vu.symm]
  · intro x hx
    rcases inA x hx with rfl|rfl|rfl|rfl <;> assumption
  · intro x hx
    rcases inA x hx with rfl|rfl|rfl|rfl
    · exact inter_extremePoints_subset_extremePoints_of_subset AC ⟨subset_convexHull ℝ _ ph,pe⟩
    · exact inter_extremePoints_subset_extremePoints_of_subset AC ⟨subset_convexHull ℝ _ qh,qe⟩
    · apply vertex_of_strict_max A f hx
      intro y hy ne
      rcases inA y hy with rfl|rfl|rfl|rfl <;> first | contradiction | linarith
    · apply vertex_of_strict_max A (-f) hx
      intro y hy ne
      change -(f y)< -(f _)
      rcases inA y hy with rfl|rfl|rfl|rfl <;> first | contradiction | linarith
  · apply Set.disjoint_left.mpr
    intro x xv inside
    have xc : x∈C := AC (interior_subset inside)
    have bounds : f x∈Ioo (f v) (f u) := inside_slab f (height_open fp fa) A (fun y hy => by
      rcases inA y hy with rfl|rfl|rfl|rfl <;> constructor <;> linarith) inside
    rcases lt_trichotomy (f x) 0 with neg|zero|pos
    · exact (maximal x (mem_filter.mpr ⟨xv,xc,neg⟩)).not_gt bounds.1
    · have gbds : g x∈Ioo (g q) (g p) := inside_slab g (height_open ga gp1) Q (fun y hy => by
        rcases inQ y hy with rfl|rfl|rfl|rfl <;> constructor <;> linarith) (interior_mono AC inside)
      rcases fz x xv zero with rfl|rfl
      · exact lt_irrefl _ gbds.2
      · exact lt_irrefl _ gbds.1
    · exact (minimal x (mem_filter.mpr ⟨xv,xc,pos⟩)).not_gt bounds.2

end
end ConvexHoles
