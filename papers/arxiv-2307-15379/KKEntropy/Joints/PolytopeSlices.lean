import KKEntropy.Joints.Polytope
import KKEntropy.Joints.PolytopeCaps
import Mathlib.MeasureTheory.Group.Prod

namespace KKEntropy.Joints
open MeasureTheory Set
open scoped Interval ENNReal
noncomputable section

/-- After fixing the last d−2 coordinates, u is one minus their sum; the
remaining inequalities on those coordinates impose a cutoff r on the first two. -/
def sectionPolygon (u r p q : ℝ) : Set (ℝ×ℝ) := {z |
  0≤z.1 ∧ 0≤z.2 ∧ z.1+z.2≤r ∧ z.1+p*z.2≤p*u ∧ z.2+q*z.1≤q*u}

private theorem measurable_polygon (u r p q : ℝ) : MeasurableSet (sectionPolygon u r p q) := by
  exact (measurableSet_le measurable_const measurable_fst).inter
    ((measurableSet_le measurable_const measurable_snd).inter
      ((measurableSet_le (measurable_fst.add measurable_snd) measurable_const).inter
        ((measurableSet_le (measurable_fst.add (measurable_const.mul measurable_snd)) measurable_const).inter
          (measurableSet_le (measurable_snd.add (measurable_const.mul measurable_fst)) measurable_const))))

def width (u p q s : ℝ) := max 0 (s-excluded u p s-excluded u q s)

theorem continuous_width (u p q : ℝ) : Continuous (width u p q) := by
  unfold width excluded
  fun_prop

private theorem excluded_le_iff {b s x u : ℝ} (hb : b≤1) (hs : s≤u) :
    excluded u b s≤x ↔ 0≤x ∧ s-x+b*x≤b*u := by
  rcases hb.eq_or_lt with eq|lt
  · subst b
    simp [excluded,hs]
  · rw [excluded,div_le_iff₀ (sub_pos.mpr lt),max_le_iff]
    constructor
    · rintro ⟨nonneg,h⟩
      exact ⟨nonneg_of_mul_nonneg_left nonneg (sub_pos.mpr lt),by linarith only [h]⟩
    · rintro ⟨nonneg,h⟩
      exact ⟨mul_nonneg nonneg (sub_nonneg.mpr lt.le),by linarith only [h]⟩

/-- Fubini along lines x+y=s, whose shear has determinant one. -/
theorem section_area_integral {u r p q : ℝ} (hr : 0≤r) (cut : r≤u) (hp : p≤1) (hq : q≤1) :
    volume.real (sectionPolygon u r p q)=∫ s in (0:ℝ)..r, width u p q s := by
  let f : ℝ×ℝ→ℝ×ℝ := fun w => (w.2,w.1-w.2)
  have keep : MeasurePreserving f := measurePreserving_prod_sub_swap volume volume
  let P := f ⁻¹' sectionPolygon u r p q
  have measurableP : MeasurableSet P := (measurable_polygon ..).preimage keep.measurable
  have lengths (s : ℝ) : volume ((Prod.mk s) ⁻¹' P) =
      (Icc 0 r).indicator (fun z => ENNReal.ofReal (width u p q z)) s := by
    by_cases hs : s∈Icc 0 r
    · rw [indicator_of_mem hs]
      have su := hs.2.trans cut
      have sec : Prod.mk s ⁻¹' P=Icc (excluded u q s) (s-excluded u p s) := by
        ext x
        change (0≤x ∧ 0≤s-x ∧ x+(s-x)≤r ∧ x+p*(s-x)≤p*u ∧ s-x+q*x≤q*u) ↔ _
        rw [mem_Icc,show x≤s-excluded u p s ↔ excluded u p s≤s-x by constructor <;> intro h <;> linarith,
          excluded_le_iff hq su,excluded_le_iff hp su]
        constructor
        · rintro ⟨x0,y0,_,px,qy⟩
          exact ⟨⟨x0,qy⟩,y0,by linarith⟩
        · rintro ⟨⟨x0,qy⟩,y0,px⟩
          exact ⟨x0,y0,by linarith [hs.2],by linarith,qy⟩
      rw [sec,Real.volume_Icc]
      simp [width,ENNReal.ofReal_max]
    · rw [indicator_of_notMem hs]
      have empty : Prod.mk s ⁻¹' P=∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro x hx
        change 0≤x ∧ 0≤s-x ∧ x+(s-x)≤r ∧ _ at hx
        exact hs ⟨by linarith [hx.1,hx.2.1],by linarith [hx.2.2.1]⟩
      rw [empty,measure_empty]
  rw [measureReal_def,←keep.measure_preimage (measurable_polygon ..).nullMeasurableSet]
  change ((volume.prod volume) P).toReal=_
  rw [Measure.prod_apply measurableP]
  simp_rw [lengths]
  rw [lintegral_indicator measurableSet_Icc,←restrict_Ioc_eq_restrict_Icc,
    ←ofReal_integral_eq_lintegral_ofReal (continuous_width u p q).integrableOn_Ioc
      (ae_of_all _ fun _ => le_max_left ..),ENNReal.toReal_ofReal (integral_nonneg (f := width u p q) (fun _ => le_max_left ..)),
    intervalIntegral.integral_of_le hr]

end
end KKEntropy.Joints
