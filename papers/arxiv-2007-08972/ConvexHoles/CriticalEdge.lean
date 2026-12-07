import ConvexHoles.CriticalEdgeLine
import ConvexHoles.WedgeGeometry

namespace ConvexHoles
open Set
open scoped Classical
noncomputable section

private theorem common_side_of_hull {B : Finset (Space 2)} (f : Space 2 →ᵃ[ℝ] ℝ)
    (avoid : ∀x∈convexHull ℝ (B:Set _),f x≠0) :
    (∀x∈B,0≤f x) ∨ (∀x∈B,f x≤0) := by
  by_cases positive : ∃u∈B,0<f u
  · left
    obtain ⟨u,ub,up⟩ := positive
    intro y yb
    by_contra! low
    have middle : (0:ℝ)∈segment ℝ (f y) (f u) := by
      rw [segment_eq_Icc (low.le.trans up.le)]
      exact ⟨low.le,up.le⟩
    rw [←image_segment ℝ f] at middle
    obtain ⟨z,seg,zero⟩ := middle
    have mem := (convex_convexHull ℝ (B:Set _)).segment_subset
      (subset_convexHull ℝ _ yb) (subset_convexHull ℝ _ ub) seg
    exact avoid z mem zero
  · right
    push_neg at positive
    exact positive

/-- The line joining the two outer vertices on the A side of a strict
separation exposes exactly their segment. Every other A point is inward. -/
theorem critical_supporting_edge {A B : Finset (Space 2)} (gp : GeneralPosition (A∪B))
    (h : Space 2 →ᵃ[ℝ] ℝ) (apart : ∀x∈A,∀y∈B,h x<h y) {a b p : Space 2}
    (aa : a∈A) (ba : b∈A) (pa : p∈A) (ab : a≠b) (ap : a≠p) (bp : b≠p)
    (ae : a∈(convexHull ℝ ((A∪B : Finset _) : Set _)).extremePoints ℝ)
    (be : b∈(convexHull ℝ ((A∪B : Finset _) : Set _)).extremePoints ℝ)
    (only : ∀x∈A,x∈(convexHull ℝ ((A∪B : Finset _) : Set _)).extremePoints ℝ → x=a ∨ x=b) :
    ∃ f : Space 2 →ᵃ[ℝ] ℝ,f a=0 ∧ f b=0 ∧ 0<f p ∧
      (∀x∈convexHull ℝ ((A∪B : Finset _) : Set _),0≤f x) ∧
      (convexHull ℝ ((A∪B : Finset _) : Set _) ∩ f ⁻¹' {0})=segment ℝ a b := by
  let V : Finset (Space 2) := A∪B
  let K := convexHull ℝ (V : Set (Space 2))
  let g := orientationHeight a b
  have avoid (x : Space 2) (xb : x∈convexHull ℝ (B:Set _)) : g x≠0 := by
    simpa [g] using extreme_line_avoids_separated_hull aa ba ab ae be h apart xb
  obtain ⟨f,onB,zero⟩ : ∃ f : Space 2 →ᵃ[ℝ] ℝ,(∀x∈B,0≤f x) ∧
      (∀x,f x=0 ↔ planarOrientation a b x=0) := by
    rcases common_side_of_hull g avoid with l|r
    · exact ⟨g,l,by simp [g]⟩
    · exact ⟨-g,fun x hx => show 0 ≤ -(g x) from neg_nonneg.mpr (r x hx),
        by simp [g]⟩
  have fa : f a=0 := (zero a).mpr (orientation_left ..)
  have fb : f b=0 := (zero b).mpr (orientation_right ..)
  have extSub : K.extremePoints ℝ ⊆ V := extremePoints_convexHull_subset
  have included : K.extremePoints ℝ ⊆ f ⁻¹' Ici 0 := by
    intro x xe
    rcases Finset.mem_union.mp (extSub xe) with xa|xb
    · change 0≤f x
      rcases only x xa xe with ea|eb
      · rw [ea,fa]
      · rw [eb,fb]
    · exact onB x xb
  have generated : convexHull ℝ (K.extremePoints ℝ)=K := by
    have comp : IsCompact K := V.finite_toSet.isCompact_convexHull ℝ
    have finite := V.finite_toSet.subset extSub
    have cv : Convex ℝ K := convex_convexHull ℝ (V : Set (Space 2))
    have eq := closure_convexHull_extremePoints comp cv
    rwa [(finite.isCompact_convexHull ℝ).isClosed.closure_eq] at eq
  have side : K ⊆ f ⁻¹' Ici 0 := by
    rw [←generated]
    exact convexHull_min included (Convex.affine_preimage f (convex_Ici _))
  have pv : p∈V := Finset.mem_union_left B pa
  have pp : f p≠0 := fun eq => orientation_nonzero gp (Finset.mem_union_left B aa)
    (Finset.mem_union_left B ba) pv ab ap bp ((zero p).mp eq)
  refine ⟨f,fa,fb,lt_of_le_of_ne (side (subset_convexHull ℝ _ pv)) pp.symm,
    fun _ hx => side hx,?_⟩
  ext x
  constructor
  · rintro ⟨xk,xf⟩
    obtain ⟨t,rfl⟩ := zero_orientation_lineMap ab ((zero x).mp xf)
    obtain ⟨low,high⟩ := extreme_line_parameter ab ae be xk
    exact ⟨1-t,t,sub_nonneg.mpr high,low,by ring,(AffineMap.lineMap_apply_module ..).symm⟩
  · intro seg
    refine ⟨(convex_convexHull ℝ (V:Set _)).segment_subset
      (subset_convexHull ℝ _ (Finset.mem_union_left B aa)) (subset_convexHull ℝ _ (Finset.mem_union_left B ba)) seg,?_⟩
    obtain ⟨r,s,_,_,sum,rfl⟩ := seg
    change f _=0
    rw [affine_mix f sum,fa,fb]
    ring

private theorem apply_cone (f : Space 2 →ᵃ[ℝ] ℝ) (p a b : Space 2) (r s : ℝ) :
    f (p+r • (a-p)+s • (b-p))=f p+r*(f a-f p)+s*(f b-f p) := by
  have A : f.linear (a-p)=f a-f p := f.linearMap_vsub a p
  have B : f.linear (b-p)=f b-f p := f.linearMap_vsub b p
  simpa [vadd_eq_add,map_add,A,B,smul_eq_mul,add_comm,add_left_comm,add_assoc]
    using f.map_vadd p (r • (a-p)+s • (b-p))

/-- Aichholzer et al., Lemma 19(iii). No right-hand point is in the
closed sector from p through the two left-hand outer vertices. -/
theorem critical_edge_wedge {A B : Finset (Space 2)} (gp : GeneralPosition (A∪B))
    (h : Space 2 →ᵃ[ℝ] ℝ) (apart : ∀x∈A,∀y∈B,h x<h y) {a b p : Space 2}
    (aa : a∈A) (ba : b∈A) (pa : p∈A) (ab : a≠b) (ap : a≠p) (bp : b≠p)
    (ae : a∈(convexHull ℝ ((A∪B : Finset _) : Set _)).extremePoints ℝ)
    (be : b∈(convexHull ℝ ((A∪B : Finset _) : Set _)).extremePoints ℝ)
    (only : ∀x∈A,x∈(convexHull ℝ ((A∪B : Finset _) : Set _)).extremePoints ℝ → x=a ∨ x=b) :
    Disjoint (planarWedge p a b) (B : Set (Space 2)) := by
  obtain ⟨f,fa,fb,fp,side,_⟩ := critical_supporting_edge gp h apart aa ba pa ab ap bp ae be only
  apply Set.disjoint_left.mpr
  rintro y ⟨r,s,hr,hs,eq⟩ yB
  have fy := side y (subset_convexHull ℝ _ (Finset.mem_union_right A yB))
  rw [eq,apply_cone,fa,fb] at fy
  have prod : 0≤(1-r-s)*f p := by nlinarith only [fy]
  have sum := nonneg_of_mul_nonneg_left prod fp
  have e := congrArg h eq
  rw [apply_cone] at e
  let M := max (h p) (max (h a) (h b))
  have lt : M<h y := max_lt (apart p pa y yB) (max_lt (apart a aa y yB) (apart b ba y yB))
  have hpM : h p≤M := le_max_left ..
  have haM : h a≤M := (le_max_left ..).trans (le_max_right ..)
  have hbM : h b≤M := (le_max_right ..).trans (le_max_right ..)
  nlinarith only [e,lt,mul_nonneg sum (sub_nonneg.mpr hpM),
    mul_nonneg hr (sub_nonneg.mpr haM),mul_nonneg hs (sub_nonneg.mpr hbM)]

end
end ConvexHoles
