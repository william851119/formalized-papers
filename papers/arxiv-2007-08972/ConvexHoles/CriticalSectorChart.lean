import ConvexHoles.CriticalSectorParameter

namespace ConvexHoles.CriticalSector
open Set Finset
open scoped Classical
noncomputable section

/-- With one of the outer vertices behind the center, any two directions
pointing strictly to the right are less than half a turn apart in this chart. -/
theorem forward_span {U V s t : ℝ} (away : U≤0 ∨ V≤0) (s0 : 0≤s) (t3 : t≤3)
    (sf : 0<U*dx s+V*dy s) (tf : 0<U*dx t+V*dy t) : t<s+2 := by
  by_contra! long
  have s1 : s≤1 := by linarith
  have t2 : 2≤t := by linarith
  have tx : dx t=t-3 := by
    by_cases h : t≤2
    · have e : t=2 := le_antisymm h t2
      norm_num [dx,e]
    · simp only [dx,if_neg h]
  simp only [dx,dy,if_pos (show s≤2 by linarith),if_pos s1] at sf
  rw [tx,dy,if_neg (show ¬t≤1 by linarith)] at tf
  have both : U≤0 ∧ V≤0 := by
    rcases away with h|h
    · refine ⟨h,le_of_not_gt (fun pos=>?_)⟩
      linarith only [sf,mul_nonpos_of_nonpos_of_nonneg h (sub_nonneg.mpr s1),
        mul_nonpos_of_nonneg_of_nonpos pos.le (neg_nonpos.mpr s0)]
    · refine ⟨le_of_not_gt (fun pos=>?_),h⟩
      linarith only [tf,mul_nonpos_of_nonneg_of_nonpos pos.le (sub_nonpos.mpr t3),
        mul_nonpos_of_nonpos_of_nonneg h (sub_nonneg.mpr t2)]
  nlinarith only [sf,tf,mul_nonpos_of_nonpos_of_nonneg (add_nonpos both.1 both.2) (sub_nonneg.mpr long)]

structure RayData {c u v : Space 2} (K : ReflexCoordinates c u v) (p : Space 2) where
  t : ℝ
  scale : ℝ
  bounds : t∈Icc (0:ℝ) 3
  positive : 0<scale
  x : K.α p=scale*dx t
  y : K.β p=scale*dy t

variable {c u v : Space 2} {K : ReflexCoordinates c u v}

theorem RayData.coordinate {p : Space 2} (P : RayData K p) (i : Fin 2) :
    p i=c i+P.scale*(dx P.t*(u i-c i)+dy P.t*(v i-c i)) := by
  have eq := K.eval (EuclideanSpace.proj (𝕜:=ℝ) i).toLinearMap.toAffineMap p
  change p i=c i+K.α p*(u i-c i)+K.β p*(v i-c i) at eq
  rw [eq,P.x,P.y]
  ring

theorem RayData.det {p q : Space 2} (P : RayData K p) (Q : RayData K q) :
    planarOrientation c p q=(P.scale*Q.scale*planarOrientation c u v)*cross P.t Q.t := by
  unfold planarOrientation cross
  rw [P.coordinate 0,P.coordinate 1,Q.coordinate 0,Q.coordinate 1]
  ring

private theorem mul_nonneg_iff_of_neg_left {a b : ℝ} (ha : a<0) : 0≤a*b ↔ b≤0 :=
  ⟨fun h=>le_of_not_gt (fun pos=>(mul_neg_of_neg_of_pos ha pos).not_ge h),
    mul_nonneg_of_nonpos_of_nonpos ha.le⟩

theorem RayData.wedge {p q z : Space 2} (P : RayData K p) (Q : RayData K q)
    (Z : RayData K z) (frame : planarOrientation c u v≠0) (lt : P.t<Q.t)
    (short : Q.t<P.t+2) : z∈planarWedge c p q ↔ P.t≤Z.t ∧ Z.t≤Q.t := by
  have neg := cross_neg P.bounds.1 Q.bounds.2 lt short
  rw [←cross_interval P.bounds.1 Q.bounds.2 lt short Z.bounds.1 Z.bounds.2]
  rcases lt_or_gt_of_ne frame with frm|frm
  · have factor (a b : ℝ) (ha : 0<a) (hb : 0<b) : a*b*planarOrientation c u v<0 :=
      mul_neg_of_pos_of_neg (mul_pos ha hb) frm
    have angle : 0<planarOrientation c p q := by
      rw [P.det Q]
      exact mul_pos_of_neg_of_neg (factor _ _ P.positive Q.positive) neg
    rw [mem_wedge_iff_sides angle,P.det Z,Z.det Q,
      mul_nonneg_iff_of_neg_left (factor _ _ P.positive Z.positive),
      mul_nonneg_iff_of_neg_left (factor _ _ Z.positive Q.positive)]
  · have factor (a b : ℝ) (ha : 0<a) (hb : 0<b) : 0<a*b*planarOrientation c u v :=
      mul_pos (mul_pos ha hb) frm
    have angle : 0<planarOrientation c q p := by
      rw [Q.det P,cross_swap Q.t P.t]
      exact mul_pos (factor _ _ Q.positive P.positive) (neg_pos.mpr neg)
    rw [wedge_swap c p q,mem_wedge_iff_sides angle,Q.det Z,Z.det P,
      mul_nonneg_iff_of_pos_left (factor _ _ Q.positive Z.positive),
      mul_nonneg_iff_of_pos_left (factor _ _ Z.positive P.positive),
      cross_swap Q.t Z.t,cross_swap Z.t P.t,neg_nonneg,neg_nonneg,and_comm]

theorem RayData.injective_dir {V : Finset (Space 2)} (gp : GeneralPosition V)
    {p q : Space 2} (P : RayData K p) (Q : RayData K q) (hc : c∈V) (hp : p∈V) (hq : q∈V)
    (cp : c≠p) (cq : c≠q) (eq : P.t=Q.t) : p=q := by
  by_contra ne
  apply orientation_nonzero gp hc hp hq cp cq ne
  rw [P.det Q,eq,cross_self,mul_zero]

theorem RayData.middle {p : Space 2} (P : RayData K p) (left : K.α p<0) (low : K.β p<0) :
    1<P.t ∧ P.t<2 := by
  rw [P.x] at left
  rw [P.y] at low
  replace left : dx P.t<0 := lt_of_not_ge (fun h=>left.not_ge (mul_nonneg P.positive.le h))
  replace low : dy P.t<0 := lt_of_not_ge (fun h=>low.not_ge (mul_nonneg P.positive.le h))
  have h : 1<P.t := by
    by_contra! h
    simp only [dx,if_pos (show P.t≤2 by linarith)] at left
    linarith
  simp only [dy,if_neg h.not_ge] at low
  exact ⟨h,by linarith⟩

end
end ConvexHoles.CriticalSector
