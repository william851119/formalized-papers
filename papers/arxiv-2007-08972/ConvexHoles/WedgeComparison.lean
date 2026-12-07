import ConvexHoles.PolygonSector
import ConvexHoles.SignatureWedges

namespace ConvexHoles
open Finset Set
open scoped Classical
noncomputable section

private theorem flip_orientation (a b c : Space 2) :
    planarOrientation b a c= -planarOrientation a b c := by unfold planarOrientation; ring

private theorem beyond_triangle {c u v p : Space 2} (h : Space 2 →ᵃ[ℝ] ℝ)
    (ori : 0<planarOrientation c u v) (w : p∈planarWedge c u v)
    (hc : h c<h p) (hu : h u<h p) (hv : h v<h p) : 0<planarOrientation u p v := by
  obtain ⟨a,b⟩ := (mem_wedge_iff_sides ori).mp w
  by_contra! neg
  have e : 0≤planarOrientation u v p := by rw [orientation_swap u p v]; linarith
  have f : 0≤planarOrientation v c p := by rwa [orientation_cyclic v c p]
  have tri := (mem_triangle_iff_sides ori).mpr ⟨a,e,f⟩
  have sub : convexHull ℝ ({c,u,v} : Set (Space 2))⊆h ⁻¹' Iio (h p) := by
    apply convexHull_min _ (Convex.affine_preimage h (convex_Iio _))
    intro x hx
    change h x<h p
    rcases hx with rfl|rfl|rfl <;> assumption
  exact lt_irrefl (h p) (sub tri)

/-- A line drawn from a vertex through a strictly interior triangle point
continues past that point to the interior of the opposite edge. -/
theorem triangle_ray_hits_edge {u z v b : Space 2} (ori : 0<planarOrientation u z v)
    (uz : 0<planarOrientation u z b) (zv : 0<planarOrientation z v b)
    (vu : 0<planarOrientation v u b) :
    ∃ y∈openSegment ℝ u v, b∈openSegment ℝ z y := by
  let A := planarOrientation z v b
  let B := planarOrientation v u b
  let C := planarOrientation u z b
  let D := planarOrientation u z v
  have a : 0<A := zv
  have beta : 0<B := vu
  have c : 0<C := uz
  have den : 0<D := ori
  have ac : 0<A+C := add_pos a c
  have total : A+B+C=D := by dsimp [A,B,C,D,planarOrientation]; ring
  let y := (A/(A+C)) • u + (C/(A+C)) • v
  refine ⟨y,⟨_,_,div_pos a ac,div_pos c ac,?_,rfl⟩,_,_,div_pos beta den,div_pos ac den,?_,?_⟩
  · exact (add_div A C (A+C)).symm.trans (div_self ac.ne')
  · rw [←add_div,show B+(A+C)=D by linarith,div_self den.ne']
  · ext i
    change B/D*z i+(A+C)/D*(A/(A+C)*u i+C/(A+C)*v i)=b i
    field_simp [ac.ne',den.ne']
    have bary : B*z i+A*u i+C*v i=b i*D := by
      fin_cases i <;> dsimp [A,B,C,D,planarOrientation] <;> ring
    linear_combination bary

/-- Observation 10. A second point in the same convex sector forces the
leftmost point into the triangle formed by it and the two boundary points. -/
theorem wedge_triangle_of_no_pentagon {A B : Finset (Space 2)} (gp : GeneralPosition (A∪B))
    (no : ¬(dividedHoles A B).Nonempty) (h : Space 2 →ᵃ[ℝ] ℝ)
    (sep : ∀ a∈A,∀ b∈B,h a<h b) {c u v b z : Space 2}
    (hc : c∈A) (hu : u∈A) (hv : v∈A) (hb : b∈B) (hz : z∈B)
    (ori : 0<planarOrientation c u v)
    (adjacent : ∀ x∈A, x∈planarWedge c u v → x=c ∨ x=u ∨ x=v)
    (bw : b∈planarWedge c u v) (zw : z∈planarWedge c u v)
    (first : ∀ y∈B,y∈planarWedge c u v → h b≤h y) (later : h b<h z) :
    b∈convexHull ℝ ({u,z,v} : Set (Space 2)) ∧
      0<planarOrientation u z b ∧ 0<planarOrientation z v b ∧
        ∃ y∈openSegment ℝ u v, b∈openSegment ℝ z y := by
  have cu : c≠u := fun eq => by subst u; simp [planarOrientation] at ori
  have cv : c≠v := fun eq => by subst v; simp at ori
  have uv : u≠v := fun eq => by subst v; simp at ori
  have av {x} (hx : x∈A) : x∈A∪B := Finset.mem_union_left _ hx
  have bv {x} (hx : x∈B) : x∈A∪B := Finset.mem_union_right _ hx
  have dis {x y} (a : x∈A) (b : y∈B) : x≠y := fun eq => (sep x a y b).ne (congrArg h eq)
  have bz : b≠z := fun eq => later.ne (congrArg h eq)
  have sector_pos {x} (xb : x∈B) (xw : x∈planarWedge c u v) :
      0<planarOrientation c u x ∧ 0<planarOrientation c x v := by
    obtain ⟨one,two⟩ := (mem_wedge_iff_sides ori).mp xw
    exact ⟨lt_of_le_of_ne one (orientation_nonzero gp (av hc) (av hu) (bv xb) cu (dis hc xb) (dis hu xb)).symm,
      lt_of_le_of_ne two (orientation_nonzero gp (av hc) (bv xb) (av hv) (dis hc xb) cv (dis hv xb).symm).symm⟩
  obtain ⟨cub,cbv⟩ := sector_pos hb bw
  obtain ⟨cuz,czv⟩ := sector_pos hz zw
  have ubv := beyond_triangle h ori bw (sep _ hc _ hb) (sep _ hu _ hb) (sep _ hv _ hb)
  have uzv := beyond_triangle h ori zw (sep _ hc _ hz) (sep _ hu _ hz) (sep _ hv _ hz)
  let Q : Finset (Space 2) := {c,u,v,b}
  have hole : Q∈holes (A∪B) 4 := leftmost_wedge_quadrilateral gp h sep hc hu hv hb cu cv uv adjacent bw first
  have both : (Q∩A).Nonempty ∧ (Q∩B).Nonempty :=
    ⟨⟨c,mem_inter.mpr ⟨by simp [Q],hc⟩⟩,⟨b,mem_inter.mpr ⟨by simp [Q],hb⟩⟩⟩
  have avoid {a p q r : Space 2} (order : ({a,p,q,r}:Finset _)=Q)
      (apq : 0<planarOrientation a p q) (apr : 0<planarOrientation a p r)
      (aqr : 0<planarOrientation a q r) (pqr : 0<planarOrientation p q r) :
      z∉quadrilateralSector a p q r := by
    apply Set.disjoint_left.mp (divided_sector_empty gp no apq apr aqr pqr (order ▸ hole) (order ▸ both))
    exact bv hz
  have noTri : ¬(0≤planarOrientation u b z ∧ 0≤planarOrientation b v z) := by
    rintro ⟨u₁,u₂⟩
    have vz : 0<planarOrientation v u z := by rwa [orientation_cyclic v u z]
    have inTri := (mem_triangle_iff_sides ubv).mpr ⟨u₁,u₂,vz.le⟩
    have left : convexHull ℝ ({u,b,v} : Set (Space 2)) ⊆ h ⁻¹' Iio (h z) := by
      apply convexHull_min _ (Convex.affine_preimage h (convex_Iio _))
      intro y hy
      change h y<h z
      rcases hy with rfl|rfl|rfl
      exacts [sep _ hu _ hz,later,sep _ hv _ hz]
    exact lt_irrefl (h z) (left inTri)
  have cyc {a p q : Space 2} (H : 0<planarOrientation a p q) :
      0<planarOrientation p q a ∧ 0<planarOrientation q a p := by
    rw [←orientation_cyclic p q a,←orientation_cyclic a p q]
    exact ⟨H,H⟩
  have n₁ : ¬0<planarOrientation u b z := by
    intro pos
    have opp := lt_of_not_ge (fun h => noTri ⟨pos.le,h⟩)
    have ban := avoid (a:=v) (p:=c) (q:=u) (r:=b) (by ext y; simp [Q]; tauto)
      (cyc ori).2 (cyc cbv).2 (cyc ubv).2 cub
    exact ban ⟨(cyc czv).2,by rw [flip_orientation b v z]; exact neg_pos.mpr opp,pos⟩
  have n₂ : ¬0<planarOrientation b v z := by
    intro pos
    have opp := lt_of_not_ge (fun h => noTri ⟨h,pos.le⟩)
    have ban := avoid (a:=b) (p:=v) (q:=c) (r:=u) (by ext y; simp [Q]; tauto)
      (cyc cbv).1 (cyc ubv).1 (cyc cub).2 (cyc ori).2
    exact ban ⟨pos,by rw [flip_orientation u b z]; exact neg_pos.mpr opp,cuz⟩
  have s₁ : 0<planarOrientation u z b := by
    rw [orientation_swap u b z]
    exact neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt n₁)
      (orientation_nonzero gp (av hu) (bv hb) (bv hz) (dis hu hb) (dis hu hz) bz))
  have s₂ : 0<planarOrientation z v b := by
    rw [flip_orientation v z b,←orientation_cyclic b v z]
    exact neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt n₂)
      (orientation_nonzero gp (bv hb) (av hv) (bv hz) (dis hv hb).symm bz (dis hv hz)))
  exact ⟨(mem_triangle_iff_sides uzv).mpr ⟨s₁.le,s₂.le,(cyc ubv).2.le⟩,s₁,s₂,
    triangle_ray_hits_edge uzv s₁ s₂ (cyc ubv).2⟩

end
end ConvexHoles
