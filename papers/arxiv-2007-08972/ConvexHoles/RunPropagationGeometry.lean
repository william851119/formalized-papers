import ConvexHoles.FlankWindows
import ConvexHoles.PolygonSector

namespace ConvexHoles
open Finset Set
open scoped Classical
noncomputable section

/-- The four chirotope signs of the counterclockwise quadrilateral
used at each stage of the double-ended wedge run. -/
structure RunQuad (p t m u : Space 2) : Prop where
  ptm : 0<planarOrientation p t m
  ptu : 0<planarOrientation p t u
  pmu : 0<planarOrientation p m u
  tmu : 0<planarOrientation t m u

private theorem slope_across (c m y : Space 2) (cm : c 0<m 0) (my : m 0<y 0) :
    0<planarOrientation c m y ↔ raySlope m c<raySlope m y := by
  rw [orientation_cyclic c m y,orientation_eq_slope_difference my.ne cm.ne.symm]
  have neg := mul_neg_of_pos_of_neg (sub_pos.mpr my) (sub_neg.mpr cm)
  constructor
  · intro pos
    rcases mul_pos_iff.mp pos with pos|pairs
    · exact False.elim (neg.not_gt pos.1)
    · exact sub_neg.mp pairs.2
  · intro lt
    exact mul_pos_of_neg_of_neg neg (sub_neg.mpr lt)

/-- From a left vertex m, a point in the immediately higher sector
and a point in the immediately lower sector stay in the same order;
both lie strictly to the right of m. -/
theorem straddle_turn {c m z t : Space 2} (cm : c 0<m 0) (mz : m 0<z 0) (mt : m 0<t 0)
    (low : 0<planarOrientation c z m) (high : 0<planarOrientation c m t) :
    0<planarOrientation m z t := by
  have neg : planarOrientation c m z<0 := by rw [orientation_swap c z m]; linarith
  have zs : raySlope m z<raySlope m c := by
    rw [orientation_cyclic c m z,orientation_eq_slope_difference mz.ne cm.ne.symm] at neg
    have first := mul_neg_of_pos_of_neg (sub_pos.mpr mz) (sub_neg.mpr cm)
    rcases mul_neg_iff.mp neg with bad|good
    · exact False.elim (first.not_gt bad.1)
    · exact sub_pos.mp good.2
  exact (orientation_pos_iff_slope_lt mz mt).mpr (zs.trans ((slope_across c m t cm mt).mp high))

/-- The two positive turns on the previous chord and the previous
induction inequality determine the next counterclockwise quadrilateral.
The low ray cannot belong to the cone spanned above the middle ray. -/
theorem propagate_quad {c p t m u : Space 2}
    (pm : m 0<p 0) (pu : u 0<p 0) (tp : t 0<p 0)
    (low : 0<planarOrientation c u m) (high : 0<planarOrientation c m p)
    (highT : 0<planarOrientation c m t)
    (prev : 0<planarOrientation m p t) (chord : 0<planarOrientation m u t) :
    RunQuad p t m u := by
  have mUp : 0<planarOrientation m u p := by
    by_contra! neg
    have side : 0≤planarOrientation m p u := by rw [orientation_swap m u p]; linarith
    have uw := (mem_wedge_iff_sides prev).mpr ⟨side,chord.le⟩
    obtain ⟨a,b,ap,bp,eq⟩ := uw
    have height : planarOrientation c m u = a*planarOrientation c m p+b*planarOrientation c m t := by
      rw [eq]
      unfold planarOrientation
      simp only [PiLp.add_apply,PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul]
      ring
    rw [orientation_swap c u m] at height
    nlinarith [mul_nonneg ap high.le,mul_nonneg bp highT.le]
  have ptm : 0<planarOrientation p t m := by rw [←orientation_cyclic m p t];exact prev
  have pmu : 0<planarOrientation p m u := by rwa [orientation_cyclic p m u]
  have tmu : 0<planarOrientation t m u := by rwa [orientation_cyclic t m u]
  have order {a b : Space 2} (ap : a 0<p 0) (bp : b 0<p 0) :
      0<planarOrientation p a b ↔ raySlope p a<raySlope p b := by
    rw [orientation_eq_slope_difference ap.ne.symm bp.ne.symm,
      mul_pos_iff_of_pos_left (mul_pos_of_neg_of_neg (sub_neg.mpr ap) (sub_neg.mpr bp)),sub_pos]
  exact ⟨ptm,(order tp pu).mpr (((order tp pm).mp ptm).trans ((order pm pu).mp pmu)),pmu,tmu⟩

/-- The old far vertex is outside the triangle on preceding and current
right points because its ray is strictly higher. The common left vertex
sees that old vertex between the two right points. -/
theorem propagate_far_turn {c p t m z : Space 2} (cm : c 0<m 0)
    (mp : m 0<p 0) (mt : m 0<t 0) (mz : m 0<z 0)
    (prior : 0<planarOrientation m p t) (low : 0<planarOrientation c z m)
    (high : 0<planarOrientation c m t) (highP : 0<planarOrientation c m p)
    (pt : 0<planarOrientation c t p) (pz : 0<planarOrientation c z p) :
    0<planarOrientation p t z := by
  have mzp := straddle_turn cm mz mp low highP
  have mzt := straddle_turn cm mz mt low high
  have out : p∉convexHull ℝ ({m,z,t}:Set (Space 2)) := by
    let f := orientationHeight c p
    have below {y : Space 2} (pos : 0<planarOrientation c y p) : f y<0 := by
      simp only [f,orientationHeight_apply,orientation_swap c y p]
      linarith
    have bound : convexHull ℝ ({m,z,t}:Set (Space 2)) ⊆ f ⁻¹' Iio 0 := by
      apply convexHull_min _ ((convex_Iio _).affine_preimage f)
      intro x hx
      rcases hx with rfl|rfl|rfl
      exacts [below highP,below pz,below pt]
    intro mem
    have bad := bound mem
    change orientationHeight c p p<0 at bad
    simpa using bad
  by_contra! neg
  have side : 0≤planarOrientation z t p := by
    rw [orientation_swap z p t,orientation_cyclic z p t]
    linarith
  exact out ((mem_triangle_iff_sides mzt).mpr ⟨mzp.le,side,by rw [orientation_cyclic t m p];exact prior.le⟩)

/-- The fourth side of the quadrilateral and the horizontal bound in
Claim 12.4 follow once convexity of the trial pentagon is excluded. -/
theorem forcing_quad_interior {p t m u z : Space 2} (Q : RunQuad p t m u)
    (one : 0<planarOrientation p t z) (two : 0<planarOrientation t m z)
    (three : 0<planarOrientation m u z) (regular : planarOrientation u p z≠0)
    (forbidden : ¬ConvexPosition ({p,t,m,u,z}:Finset _))
    (mp : m 0<p 0) (up : u 0<p 0) (tp : t 0<p 0) (separate : z 0≠p 0) :
    0<planarOrientation u p z ∧ z 0<p 0 ∧ z∈convexHull ℝ ({p,t,m,u}:Set (Space 2)) := by
  have last : 0<planarOrientation u p z := by
    by_contra! neg
    have rev : 0<planarOrientation p u z := by
      rw [orientation_cyclic p u z,orientation_swap u p z]
      linarith [neg.lt_of_ne regular]
    exact forbidden (convex_five_in_sector Q.ptm Q.ptu Q.pmu Q.tmu ⟨one,rev,three⟩)
  have inside : z∈convexHull ℝ ({p,t,m,u}:Set (Space 2)) := by
    by_cases diag : 0≤planarOrientation p m z
    · apply convexHull_mono (s:=({p,m,u}:Set (Space 2))) _ ((mem_triangle_iff_sides Q.pmu).mpr ⟨diag,three.le,last.le⟩)
      intro x hx;rcases hx with rfl|rfl|rfl <;> simp
    · have flip : 0≤planarOrientation m p z := by rw [orientation_cyclic m p z,orientation_swap p m z];linarith
      apply convexHull_mono (s:=({p,t,m}:Set (Space 2))) _ ((mem_triangle_iff_sides Q.ptm).mpr ⟨one.le,two.le,flip⟩)
      intro x hx;rcases hx with rfl|rfl|rfl <;> simp
  let L := (EuclideanSpace.proj (𝕜:=ℝ) (ι:=Fin 2) 0).toLinearMap
  have bound : convexHull ℝ ({p,t,m,u}:Set (Space 2))⊆L ⁻¹' Iic (p 0) := by
    apply convexHull_min _ ((convex_Iic _).linear_preimage L)
    intro x hx
    change x 0≤p 0
    rcases hx with rfl|rfl|rfl|rfl
    exacts [le_rfl,tp.le,mp.le,up.le]
  exact ⟨last,(show z 0≤p 0 from bound inside).lt_of_ne separate,inside⟩

end
end ConvexHoles
