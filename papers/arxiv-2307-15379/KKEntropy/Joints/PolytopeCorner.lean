import KKEntropy.Joints.PolytopeCaps

namespace KKEntropy.Joints
open Set
noncomputable section

def corner (u p q : ℝ) := if p*q=1 then u else u*(p+q-2*p*q)/(1-p*q)

theorem corner_comm (u p q : ℝ) : corner u p q=corner u q p := by
  simp only [corner,mul_comm q p,add_comm q p,show 2*q*p=2*p*q by ring]

private theorem one_mul_eq {p q : ℝ} (hp : p∈Icc 0 1) (hq : q∈Icc 0 1) (h : p*q=1) :
    p=1 ∧ q=1 := by
  constructor
  · exact le_antisymm hp.2 (by nlinarith [mul_nonneg hp.1 (sub_nonneg.mpr hq.2)])
  · exact le_antisymm hq.2 (by nlinarith [mul_nonneg hq.1 (sub_nonneg.mpr hp.2)])

theorem corner_bounds {u p q : ℝ} (hu : 0≤u) (hp : p∈Icc 0 1) (hq : q∈Icc 0 1) :
    p*u≤corner u p q ∧ q*u≤corner u p q ∧ corner u p q≤u := by
  by_cases h : p*q=1
  · obtain ⟨rfl,rfl⟩ := one_mul_eq hp hq h
    simp [corner]
  · have den : 0<1-p*q := sub_pos.mpr (lt_of_le_of_ne (by nlinarith [mul_nonneg hp.1 (sub_nonneg.mpr hq.2),hp.2]) h)
    simp only [corner,if_neg h,le_div_iff₀ den,div_le_iff₀ den]
    refine ⟨?_,?_,?_⟩
    · nlinarith only [mul_nonneg (mul_nonneg hu hq.1) (sq_nonneg (1-p))]
    · nlinarith only [mul_nonneg (mul_nonneg hu hp.1) (sq_nonneg (1-q))]
    · nlinarith only [mul_nonneg (mul_nonneg hu (sub_nonneg.mpr hp.2)) (sub_nonneg.mpr hq.2)]

theorem excluded_nonneg {u b s : ℝ} (hb : b≤1) : 0≤excluded u b s :=
  div_nonneg (le_max_left ..) (sub_nonneg.mpr hb)

theorem excluded_le_sum {u b s : ℝ} (hb : b∈Icc 0 1) (hs : s∈Icc 0 u) : excluded u b s≤s := by
  rcases hb.2.eq_or_lt with eq|lt
  · simp [excluded,eq,hs.1]
  · rw [excluded,div_le_iff₀ (sub_pos.mpr lt)]
    exact max_le (mul_nonneg hs.1 (sub_nonneg.mpr lt.le)) (by nlinarith [mul_nonneg hb.1 (sub_nonneg.mpr hs.2)])

private theorem clear_facets {p q : ℝ} (lp : p<1) (lq : q<1) (u s : ℝ) :
    (s-(s-p*u)/(1-p)-(s-q*u)/(1-q))*((1-p)*(1-q))=
      u*(p+q-2*p*q)-s*(1-p*q) := by
  field_simp [(sub_pos.mpr lp).ne',(sub_pos.mpr lq).ne']
  ring

/-- The two excluded segments are disjoint before the intersection of the facets. -/
theorem before_corner {u p q s : ℝ} (hu : 0≤u) (hp : p∈Icc 0 1) (hq : q∈Icc 0 1)
    (hz : 0≤s) (h : s≤corner u p q) : 0≤s-excluded u p s-excluded u q s := by
  have hs := h.trans (corner_bounds hu hp hq).2.2
  by_cases ap : s≤p*u
  · rw [show excluded u p s=0 by simp [excluded,max_eq_left (sub_nonpos.mpr ap)]]
    linarith [excluded_le_sum hq ⟨hz,hs⟩]
  by_cases aq : s≤q*u
  · rw [show excluded u q s=0 by simp [excluded,max_eq_left (sub_nonpos.mpr aq)]]
    linarith [excluded_le_sum hp ⟨hz,hs⟩]
  have lp : p<1 := lt_of_le_of_ne hp.2 (by intro eq; rw [eq,one_mul] at ap; contradiction)
  have lq : q<1 := lt_of_le_of_ne hq.2 (by intro eq; rw [eq,one_mul] at aq; contradiction)
  have den : 0<1-p*q := by nlinarith [mul_nonneg hp.1 (sub_nonneg.mpr hq.2)]
  rw [corner,if_neg (by linarith : p*q≠1),le_div_iff₀ den] at h
  simp only [excluded,max_eq_right (sub_nonneg.mpr (le_of_not_ge ap)),
    max_eq_right (sub_nonneg.mpr (le_of_not_ge aq))]
  apply nonneg_of_mul_nonneg_left (b := (1-p)*(1-q)) _ (mul_pos (sub_pos.mpr lp) (sub_pos.mpr lq))
  rw [clear_facets lp lq]
  linarith only [h]

/-- After the corner, the slice is empty (up to its endpoints). -/
theorem after_corner {u p q s : ℝ} (hu : 0≤u) (hp : p∈Icc 0 1) (hq : q∈Icc 0 1)
    (hs : s≤u) (h : corner u p q<s) : s-excluded u p s-excluded u q s≤0 := by
  have eqp := (corner_bounds hu hp hq).1.trans_lt h
  have eqq := (corner_bounds hu hp hq).2.1.trans_lt h
  rcases hp.2.eq_or_lt with eq|lp
  · subst p
    exact (hs.not_gt (by simpa using eqp)).elim
  rcases hq.2.eq_or_lt with eq|lq
  · subst q
    exact (hs.not_gt (by simpa using eqq)).elim
  have den : 0<1-p*q := by nlinarith [mul_nonneg hp.1 (sub_nonneg.mpr hq.2)]
  rw [corner,if_neg (by linarith : p*q≠1),div_lt_iff₀ den] at h
  simp only [excluded,max_eq_right (sub_nonneg.mpr eqp.le),max_eq_right (sub_nonneg.mpr eqq.le)]
  apply nonpos_of_mul_nonpos_left (b := (1-p)*(1-q)) _ (mul_pos (sub_pos.mpr lp) (sub_pos.mpr lq))
  rw [clear_facets lp lq]
  linarith only [h]

end
end KKEntropy.Joints
