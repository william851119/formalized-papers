import TightJoints.Structural.ApexCoordinates

namespace TightJoints.Structural
open KKEntropy.Joints Kakeya MvPolynomial Finset
open scoped Classical
noncomputable section
variable {K P L : Type*} [Field K] [Fintype P] [Fintype L] {d : ℕ}
    {C : Configuration K P L d}

omit [Fintype L] in
/-- At a joint use its own abscissa 0 on its marked axis. -/
private theorem has_axis_parameter (q : P) (i : Fin d) (v : C.linePoints (C.pick q i)) :
    ∃t : K,C.point v=C.chart q (linePoint 0 (axis i) t) := by
  obtain ⟨j,hj⟩ := (C.mem_star ..).mp ((C.mem_linePoints ..).mp v.property)
  obtain ⟨a,ha⟩ := C.incident v j
  obtain ⟨s,hs⟩ := C.incident q i
  rw [hj] at ha
  exact ⟨a-s,by rw [C.chart_axis,ha,hs,sub_smul]; abel⟩

private def axis_parameters (q : P) (i : Fin d) : C.linePoints (C.pick q i) ↪ K where
  toFun v := (has_axis_parameter q i v).choose
  inj' := by
    intro v w eq
    apply Subtype.ext
    apply C.distinct
    dsimp only at eq
    rw [(has_axis_parameter q i v).choose_spec,(has_axis_parameter q i w).choose_spec,eq]

/-- Coefficients of the univariate polynomial left by a transverse derivative
on the i-axis are the coefficients with the specified transverse exponents. -/
theorem coefficient_on_axis (i : Fin d) (b : Exponent d) (bi : b i=0) (t : ℕ)
    (f : Poly (Fin d) K) :
    (lineRestriction 0 (axis i) (hasse b f)).coeff t=coeff (b+Finsupp.single i t) f := by
  let a := b+Finsupp.single i t
  have ai : a i=t := by simp [a,bi]
  have er : a.erase i=b := by
    ext j
    by_cases h : i=j
    · subst j; simp [bi]
    · simp [a,Finsupp.erase_ne (Ne.symm h)]
  simpa only [er,ai,a] using transverse_coeff i a f

/-- The polynomial appearing in the change to the second joint's coordinates. -/
def transverseRestriction (q : P) (i : Fin d) (b : Exponent d) (f : Poly (Fin d) K) :=
  lineRestriction 0 (axis i) (hasse b (pull (C.chart q) f))

/-- Page 26's strengthened root count at q, with ordinary natural orders, all
boundary terms retained. The other marked joints contribute k−|b| each;
the transverse order on the j-line gives the extra term at q. -/
theorem transverse_root_count {M ε : ℝ} (tight : Tight C M) (hd : 0<d) (nontrivial : (d:ℝ)<M)
    {n k : ℕ} {f : Poly (Fin d) K} (degree : f.totalDegree≤n)
    (hk : k=⌈((1-ε)*d/M)*n⌉₊) (jets : ∀v,Vanishes k (C.point v) f)
    (q : P) (i j : Fin d) (ji : j≠i) (b : Exponent d) (bi : b i=0)
    (nonzero : transverseRestriction (C:=C) q i b f≠0) :
    ((C.linePoints (C.pick q i)).card-1)*(k-b.degree)+
      (⌈lineSlope d M ε*n⌉₊-(b.degree-b j))≤n-b.degree := by
  let A := C.linePoints (C.pick q i)
  let q₀ : A := ⟨q,(C.mem_linePoints ..).mpr ((C.mem_star ..).mpr ⟨i,rfl⟩)⟩
  let e := axis_parameters (C:=C) q i
  let D := pull (C.chart q) f
  let g := transverseRestriction (C:=C) q i b f
  let high := ⌈lineSlope d M ε*n⌉₊-(b.degree-b j)
  let orders (t : K) := if t=0 then high else k-b.degree
  have e0 : e q₀=0 := by
    have pos := (has_axis_parameter q i q₀).choose_spec
    change C.point q=C.chart q (linePoint 0 (axis i) (e q₀)) at pos
    have eq := (C.chart q).injective ((C.chart_zero q).trans pos)
    simpa [linePoint,axis] using (congrFun eq i).symm
  have roots (t : K) (ht : t∈univ.map e) : (Polynomial.X-Polynomial.C t)^(orders t)∣g := by
    by_cases h : t=0
    · subst t
      simp only [orders,if_pos rfl,map_zero,sub_zero]
      apply Polynomial.X_pow_dvd_iff.mpr
      intro s hs
      change (lineRestriction 0 (axis i) (hasse b D)).coeff s=0
      rw [coefficient_on_axis i b bi]
      by_contra nz
      have jets' : ∀v,Vanishes ⌈((1-ε)*d/M)*n⌉₊ (C.point v) f := hk ▸ jets
      have lower := transverse_order tight hd nontrivial degree jets' (q:=q)
        (a:=b+Finsupp.single i s) nz j
      have lim : b.degree-b j+s<⌈lineSlope d M ε*n⌉₊ := by dsimp [high] at hs; omega
      have bj : b j≤b.degree := by rw [Finsupp.degree_eq_sum]; exact single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ j)
      have lt := Nat.lt_ceil.mp lim
      simp only [map_add,Finsupp.degree_single,Finsupp.add_apply,Finsupp.single_eq_of_ne ji,
        add_zero,Nat.cast_add,Nat.cast_sub bj] at lower lt
      linarith
    · obtain ⟨v,_,rfl⟩ := mem_map.mp ht
      simp only [orders,if_neg h]
      apply line_jet_dvd _ _ _ _ (derivative_vanishes ?_ b)
      apply (vanishes_pull ..).mpr
      change Vanishes k (C.chart q (linePoint 0 (axis i) (has_axis_parameter q i v).choose)) f
      rw [←(has_axis_parameter q i v).choose_spec]
      exact jets _
  have deg_g : g.natDegree≤n-b.degree := (natDegree_lineRestriction_le ..).trans
    ((hasse_totalDegree_le ..).trans (Nat.sub_le_sub_right ((degree_pull ..).trans degree) _))
  have bound : (∑t∈univ.map e,orders t)≤g.natDegree :=
    le_of_not_gt (fun gt => nonzero (zero_of_many_roots _ _ _ roots gt))
  rw [sum_map] at bound
  have o (v : A) : orders (e v)=if v=q₀ then high else k-b.degree := by
    dsimp only [orders]
    by_cases hv : v=q₀
    · subst v; simp [e0]
    · simp [hv,show e v≠0 from fun h => hv (e.injective (h.trans e0.symm))]
  simp only [o] at bound
  have sum : (∑v : A,if v=q₀ then high else k-b.degree)=((A.card-1)*(k-b.degree))+high := by
    rw [←sum_erase_add _ _ (mem_univ q₀),if_pos rfl]
    congr 1
    rw [sum_congr rfl (fun v hv => if_neg (mem_erase.mp hv).1),sum_const,
      card_erase_of_mem (mem_univ _),card_univ,Fintype.card_coe,nsmul_eq_mul,Nat.cast_id]
  exact sum ▸ bound.trans deg_g

end
end TightJoints.Structural
