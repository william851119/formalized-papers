import ConvexHoles.SignatureWedges
import ConvexHoles.HoleExtension

namespace ConvexHoles
open Finset Set
open scoped Classical
noncomputable section

/-- The angular region swept along the longer arc between two rays,
including the boundary rays. -/
def reflexWedge (c u v : Space 2) : Set (Space 2) :=
  {x | ¬∃ r s : ℝ,0<r ∧ 0<s ∧ x=c+r • (u-c)+s • (v-c)}

private theorem linear_combination (c u v x : Space 2) (ne : planarOrientation c u v≠0) :
    ∃ r s : ℝ,x=c+r • (u-c)+s • (v-c) := by
  refine ⟨planarOrientation c x v/planarOrientation c u v,planarOrientation c u x/planarOrientation c u v,?_⟩
  ext k
  change x k=c k+(planarOrientation c x v/planarOrientation c u v)*(u k-c k)+
    (planarOrientation c u x/planarOrientation c u v)*(v k-c k)
  field_simp [ne]
  have cases : k=0 ∨ k=1 := by fin_cases k <;> decide
  rcases cases with rfl|rfl <;> unfold planarOrientation <;> ring

theorem affine_on_coordinates (f : Space 2 →ᵃ[ℝ] ℝ) (c u v : Space 2) (r s : ℝ) :
    f (c+r • (u-c)+s • (v-c))=f c+r*(f u-f c)+s*(f v-f c) := by
  have hu : f.linear (u-c)=f u-f c := f.linearMap_vsub u c
  have hv : f.linear (v-c)=f v-f c := f.linearMap_vsub v c
  have e := f.map_vadd c (r • (u-c)+s • (v-c))
  simpa [vadd_eq_add,map_add,hu,hv,smul_eq_mul,add_comm,add_left_comm,add_assoc] using e

structure ReflexCoordinates (c u v : Space 2) where
  α : Space 2 →ᵃ[ℝ] ℝ
  β : Space 2 →ᵃ[ℝ] ℝ
  αc : α c=0
  αu : α u=1
  αv : α v=0
  βc : β c=0
  βu : β u=0
  βv : β v=1
  eval : ∀ f : Space 2 →ᵃ[ℝ] ℝ,∀x,f x=f c+α x*(f u-f c)+β x*(f v-f c)
  wide : ∀x,x∈reflexWedge c u v ↔ α x≤0 ∨ β x≤0

theorem reflex_coordinates {V : Finset (Space 2)} (gp : GeneralPosition V)
    {c u v : Space 2} (ca : c∈V) (ua : u∈V) (va : v∈V) (cu : c≠u) (cv : c≠v) (uv : u≠v) :
    Nonempty (ReflexCoordinates c u v) := by
  obtain ⟨α,ac,av,au,_⟩ := planar_height gp ca va ua cv cu.symm uv
  obtain ⟨β,bc,bu,bv,_⟩ := planar_height gp ca ua va cu cv.symm uv.symm
  have coords {x r s} (eq : x=c+r • (u-c)+s • (v-c)) : α x=r ∧ β x=s := by
    subst x
    simp [affine_on_coordinates,ac,av,au,bc,bu,bv]
  have own (x) : x=c+α x • (u-c)+β x • (v-c) := by
    obtain ⟨r,s,h⟩ := linear_combination c u v x (orientation_nonzero gp ca ua va cu cv uv)
    obtain ⟨e,t⟩ := coords h
    simpa [e,t] using h
  refine ⟨⟨α,β,ac,au,av,bc,bu,bv,fun f x=>?_,fun x=>?_⟩⟩
  · conv_lhs => rw [own x,affine_on_coordinates]
  · constructor
    · intro w
      by_contra! other
      exact w ⟨α x,β x,other.1,other.2,own x⟩
    · intro h
      rintro ⟨r,s,pr,ps,e⟩
      obtain ⟨er,es⟩ := coords e
      exact h.elim (fun v=>pr.not_ge (er ▸ v)) (fun v=>ps.not_ge (es ▸ v))

/-- All vertices of a genuine hole except for a marked configuration
point lie in an open half-plane bounded by a line through that point. -/
theorem angular_support {V H : Finset (Space 2)} (gp : GeneralPosition V)
    (hole : IsHole V H) {c : Space 2} (cm : c∈V) :
    ∃ f : Space 2 →ᵃ[ℝ] ℝ,∀x∈H,x≠c → f c<f x := by
  have outside : c∉convexHull ℝ ((H.erase c : Finset (Space 2)) : Set _) := by
    by_cases ch : c∈H
    · exact (extreme_iff_not_in_erase ch).mp (hole.2.1 c ch)
    · exact fun inside=>ch (points_in_hole_hull gp hole cm
        (convexHull_mono (𝕜:=ℝ) (Finset.coe_subset.mpr (erase_subset ..)) inside))
  obtain ⟨f,t,low,high⟩ := geometric_hahn_banach_closed_point
    (convex_convexHull ℝ _) ((H.erase c).finite_toSet.isClosed_convexHull ℝ) outside
  refine ⟨-f.toLinearMap.toAffineMap,fun x xh xc=>?_⟩
  exact neg_lt_neg ((low x (subset_convexHull ℝ _ (mem_erase.mpr ⟨xc,xh⟩))).trans high)

end
end ConvexHoles
