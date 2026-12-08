import KKEntropy.Joints.PolytopeCorner
import KKEntropy.Joints.PolytopeSlices

namespace KKEntropy.Joints
open MeasureTheory Set intervalIntegral
open scoped Interval
noncomputable section

private def signedWidth (u p q s : ℝ) := s-excluded u p s-excluded u q s

private theorem cont_signed (u p q : ℝ) : Continuous (signedWidth u p q) := by
  unfold signedWidth excluded
  fun_prop

private theorem signed_area {u p q r : ℝ} (hr : 0≤r) (hu : 0≤u) (hp : 0≤p) (hq : 0≤q) :
    (∫ s in 0..r, signedWidth u p q s)=r^2/2-capArea u p r-capArea u q r := by
  have cont (b : ℝ) : Continuous (excluded u b) := by unfold excluded; fun_prop
  unfold signedWidth
  rw [intervalIntegral.integral_sub (f := fun s : ℝ => s-excluded u p s) (g := excluded u q)
      (continuous_id.sub (cont p) |>.intervalIntegrable 0 r)
      ((cont q).intervalIntegrable 0 r),
    intervalIntegral.integral_sub (f := fun s : ℝ => s) (continuous_id.intervalIntegrable 0 r)
      ((cont p).intervalIntegrable 0 r),integral_id,integral_excluded hu hp hr,integral_excluded hu hq hr]
  simp

/-- The paper's clipped-triangle calculation. The truncation is lowered to
the facet intersection exactly when the later cross-sections vanish. -/
theorem section_area {u r p q : ℝ} (hr : 0≤r) (cut : r≤u) (hp : p∈Icc 0 1) (hq : q∈Icc 0 1) :
    let c := min r (corner u p q)
    volume.real (sectionPolygon u r p q)=c^2/2-capArea u p c-capArea u q c := by
  let c := min r (corner u p q)
  have hu := hr.trans cut
  have hc : 0≤c := le_min hr ((mul_nonneg hp.1 hu).trans (corner_bounds hu hp hq).1)
  have cr : c≤r := min_le_left ..
  have tail : (∫ s in c..r, width u p q s)=0 := by
    rw [intervalIntegral.integral_of_le cr]
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc] with s hs
    have csmall : corner u p q<s := (min_lt_iff.mp hs.1).resolve_left (not_lt_of_ge hs.2)
    exact max_eq_left (after_corner hu hp hq (hs.2.trans cut) csmall)
  rw [section_area_integral hr cut hp.2 hq.2,
    ←integral_add_adjacent_intervals ((continuous_width u p q).intervalIntegrable 0 c)
      ((continuous_width u p q).intervalIntegrable c r),tail,add_zero]
  change _=c^2/2-capArea u p c-capArea u q c
  rw [←signed_area hc hu hp.1 hq.1]
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le hc] at hs
  exact max_eq_right (before_corner hu hp hq hs.1 (hs.2.trans (min_le_right ..)))

private theorem area_lower {u r p q c : ℝ} (hc : 0≤c) (cr : c≤r) (cut : r≤u)
    (hp : p∈Icc 0 1) (hq : q∈Icc 0 1) :
    c^2/2-capArea u p c-capArea u q c ≤ volume.real (sectionPolygon u r p q) := by
  rw [←signed_area hc ((hc.trans cr).trans cut) hp.1 hq.1,section_area_integral (hc.trans cr) cut hp.2 hq.2]
  apply le_trans (intervalIntegral.integral_mono_on hc ((cont_signed u p q).intervalIntegrable 0 c)
    ((continuous_width u p q).intervalIntegrable 0 c) (fun _ _ => le_max_right ..))
  exact intervalIntegral.integral_mono_interval le_rfl hc cr (ae_of_all _ fun _ => le_max_left ..)
    ((continuous_width u p q).intervalIntegrable 0 r)

theorem section_area_midpoint {u r p q : ℝ} (hr : 0≤r) (cut : r≤u) (hp : p∈Icc 0 1) (hq : q∈Icc 0 1) :
    volume.real (sectionPolygon u r p q)≤volume.real (sectionPolygon u r ((p+q)/2) ((p+q)/2)) := by
  have hu := hr.trans cut
  let c := min r (corner u p q)
  have hc : 0≤c := le_min hr ((mul_nonneg hp.1 hu).trans (corner_bounds hu hp hq).1)
  have hm : (p+q)/2∈Icc (0:ℝ) 1 := ⟨by linarith [hp.1,hq.1],by linarith [hp.2,hq.2]⟩
  have cr : c≤r := min_le_left ..
  have lower := area_lower hc cr cut hm hm
  have avg := cap_midpoint (cr.trans cut) hp.2 hq.2
  rw [section_area hr cut hp hq]
  change c^2/2-capArea u p c-capArea u q c≤_
  linarith

/-- Full (untruncated) slice. The branch p=q=1 is the whole simplex. -/
theorem full_area {u p q : ℝ} (hu : 0≤u) (hp : p∈Icc 0 1) (hq : q∈Icc 0 1) :
    volume.real (sectionPolygon u u p q)=
      if p*q=1 then u^2/2 else u^2*p*q*(2-p-q)/(2*(1-p*q)) := by
  obtain ⟨pc,qc,uc⟩ := corner_bounds hu hp hq
  rw [section_area hu le_rfl hp hq]
  simp only [min_eq_right uc,capArea,max_eq_right (sub_nonneg.mpr pc),max_eq_right (sub_nonneg.mpr qc)]
  by_cases p1 : p=1
  · subst p
    by_cases q1 : q=1
    · subst q; simp [corner]
    · have nq : 1-q≠0 := sub_ne_zero.mpr (Ne.symm q1)
      simp only [corner,one_mul,q1,if_false,mul_one,mul_zero,sub_self,div_zero,sub_zero]
      field_simp [nq]
      ring
  by_cases q1 : q=1
  · subst q
    have np : 1-p≠0 := sub_ne_zero.mpr (Ne.symm p1)
    simp only [corner,mul_one,p1,if_false,one_mul,sub_self]
    simp only [mul_zero,div_zero,sub_zero]
    field_simp [np]
    ring
  have prod : p*q≠1 := by intro h; nlinarith [mul_nonneg hp.1 (sub_nonneg.mpr hq.2), lt_of_le_of_ne hp.2 p1]
  simp only [corner,if_neg prod]
  field_simp [sub_ne_zero.mpr (Ne.symm p1),sub_ne_zero.mpr (Ne.symm q1),sub_ne_zero.mpr prod.symm]
  ring

theorem full_area_strict {p q : ℝ} (hp : p∈Icc 0 1) (hq : q∈Icc 0 1) (diff : p≠q) :
    volume.real (sectionPolygon 1 1 p q)<volume.real (sectionPolygon 1 1 ((p+q)/2) ((p+q)/2)) := by
  let m := (p+q)/2
  have hm0 : 0≤m := by dsimp [m]; linarith [hp.1,hq.1]
  have hm1 : m<1 := by dsimp [m]; rcases lt_or_gt_of_ne diff with h|h <;> linarith [hp.2,hq.2]
  have prod : p*q<m*m := by dsimp [m]; nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr diff)]
  have mm : m*m<1 := by nlinarith [mul_pos (sub_pos.mpr hm1) (show 0<1+m by linarith)]
  have pq := prod.trans mm
  rw [full_area zero_le_one hp hq,full_area zero_le_one ⟨hm0,hm1.le⟩ ⟨hm0,hm1.le⟩]
  change (if p*q=1 then _ else _) < if m*m=1 then _ else _
  rw [if_neg pq.ne,if_neg mm.ne, div_lt_div_iff₀ (by linarith : 0<2*(1-p*q)) (by linarith : 0<2*(1-m*m))]
  have eq : 2-p-q=2-2*m := by dsimp [m]; ring
  rw [eq]
  nlinarith only [mul_pos (sub_pos.mpr prod) (sub_pos.mpr hm1)]

end
end KKEntropy.Joints
