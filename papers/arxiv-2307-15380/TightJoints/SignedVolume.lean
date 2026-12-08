import TightJoints.StoppingVolume
import TightJoints.SignedOrders
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

namespace TightJoints.Lines
open KKEntropy.Joints Kakeya Finset MeasureTheory Filter Set Metric
open scoped Classical Topology Pointwise
noncomputable section
variable {d : ℕ}

/-- Normalized lattice points in the full priority polytope before the strict visit cutoff. -/
def signedGrid (β : Fin d→ℝ) (n v : ℕ) : Finset (Exponent d) :=
  (boundedExponents d n).filter fun a => a.degree<v ∧ (fun i => (a i:ℝ)/n)∈S β 1

private theorem norm_sum (a : Exponent d) (n : ℕ) : (∑ i,(a i:ℝ)/n)=(a.degree:ℝ)/n := by
  rw [←sum_div,Finsupp.degree_eq_sum,Nat.cast_sum]

private theorem upper (β : Fin d→ℝ) {r : ℝ} (V : ℕ→ℕ)
    (cv : Tendsto (fun n : ℕ => (V n:ℝ)/n) atTop (𝓝 r)) {y : ℝ} (large : polyVolume β r<y) :
    ∀ᶠ n : ℕ in atTop, ((signedGrid β n (V n)).card:ℝ)*(1/(n:ℝ))^d<y := by
  obtain ⟨k,hk⟩ := ((cutoff_volume β r).eventually_lt_const large).exists
  let R := r+1/((k:ℝ)+1)
  have room : r<R := lt_add_of_pos_right _ (by positivity)
  filter_upwards [(tendsto_grid_volume (isCompact_S β R)).eventually_lt_const hk,
    cv.eventually_lt_const room,eventually_gt_atTop (0:ℕ)] with n bound cut hn
  apply lt_of_le_of_lt (count_grid_le hn _ (isCompact_S β R) _) bound
  intro a ha
  obtain ⟨_,cutoff,h⟩ := mem_filter.mp ha
  refine ⟨h.1,?_,h.2.2⟩
  rw [norm_sum]
  exact (div_le_div_of_nonneg_right (Nat.cast_le.mpr cutoff.le) (Nat.cast_nonneg n)).trans cut.le

private def cell (n : ℕ) (a : Exponent d) : Set (Fin d→ℝ) :=
  Set.univ.pi fun i => Ico ((a i:ℝ)/n) (((a i:ℝ)+1)/n)

private theorem cell_volume {n : ℕ} (hn : 0<n) (a : Exponent d) : volume.real (cell n a)=(1/(n:ℝ))^d := by
  have np : (0:ℝ)<n := Nat.cast_pos.mpr hn
  have le : (fun i => (a i:ℝ)/n)≤(fun i => ((a i:ℝ)+1)/n) := fun i =>
    div_le_div_of_nonneg_right (le_add_of_nonneg_right zero_le_one) np.le
  rw [cell,measureReal_def,Real.volume_pi_Ico_toReal le]
  simp only [←sub_div,add_sub_cancel_left,prod_const,card_univ,Fintype.card_fin]

private theorem round_mem {β : Fin d→ℝ} (bn : ∀i,0≤β i) {n v : ℕ} (hn : 0<n)
    {x : Fin d→ℝ} (h : x∈S β 1) (cut : (∑j,x j)<(v:ℝ)/n) :
    ∃a∈signedGrid β n v,x∈cell n a := by
  have np : (0:ℝ)<n := Nat.cast_pos.mpr hn
  let a : Exponent d := Finsupp.equivFunOnFinite.symm (fun i => ⌊x i*n⌋₊)
  have aval (i) : a i = ⌊x i*n⌋₊ := rfl
  let y (i : Fin d) := (a i:ℝ)/n
  have xy (i) : y i≤x i := (div_le_iff₀ np).mpr (aval i ▸ Nat.floor_le (mul_nonneg (h.1 _) np.le))
  have sumle := sum_le_sum (s:=(univ : Finset (Fin d))) (fun i _ => xy i)
  have degree : (a.degree:ℝ)/n≤1 := (norm_sum a n) ▸ sumle.trans h.2.1
  have stopped : (a.degree:ℝ)/n<(v:ℝ)/n := (norm_sum a n) ▸ sumle.trans_lt cut
  refine ⟨a,mem_filter.mpr ⟨mem_boundedExponents.mpr (by exact_mod_cast (div_le_one np).mp degree),
    by exact_mod_cast (div_lt_div_iff_of_pos_right np).mp stopped,fun i => div_nonneg (Nat.cast_nonneg _) np.le,
    sumle.trans h.2.1,?_⟩,?_⟩
  · intro i
    have less : (∑j,y j)-y i ≤ (∑j,x j)-x i := by
      rw [←sum_erase_add univ y (mem_univ i),←sum_erase_add univ x (mem_univ i),add_sub_cancel_right,add_sub_cancel_right]
      exact sum_le_sum (fun j _ => xy j)
    exact (add_le_add (xy i) (mul_le_mul_of_nonneg_left less (bn i))).trans (h.2.2 i)
  · intro i _
    refine ⟨xy i,(lt_div_iff₀ np).mpr ?_⟩
    rw [aval]
    exact Nat.lt_floor_add_one _

private theorem shrink_lower {β : Fin d→ℝ} (bn : ∀i,0≤β i) {r : ℝ} (r1 : r≤1) {c : ℝ} (cn : 0≤c) (c1 : c≤1)
    {n v : ℕ} (hn : 0<n) (room : c*r<(v:ℝ)/n) :
    c^d*polyVolume β r ≤ ((signedGrid β n v).card:ℝ)*(1/(n:ℝ))^d := by
  let A := signedGrid β n v
  have sub : c • S β r ⊆ ⋃a∈A,cell n a := by
    rintro _ ⟨x,hx,rfl⟩
    have sum : (∑i,(c • x) i)=c*∑i,x i := by simp [mul_sum,Pi.smul_apply,smul_eq_mul]
    have bound := mul_le_mul_of_nonneg_left hx.2.1 cn
    have hx' : c • x∈S β 1 := by
      refine ⟨fun i => mul_nonneg cn (hx.1 i),sum ▸ ?_,fun i => ?_⟩
      · exact bound.trans ((mul_le_mul_of_nonneg_left r1 cn).trans (by simpa using c1))
      · rw [sum]
        change c*x i+β i*(c*∑j,x j-c*x i)≤β i
        calc
          _ = c*(x i+β i*((∑j,x j)-x i)) := by ring
          _ ≤ c*β i := mul_le_mul_of_nonneg_left (hx.2.2 i) cn
          _ ≤ β i := mul_le_of_le_one_left (bn i) c1
    obtain ⟨a,ha,xa⟩ := round_mem (v:=v) bn hn hx' (by rw [sum]; exact bound.trans_lt room)
    exact Set.mem_iUnion₂.mpr ⟨a,ha,xa⟩
  have finite (a : Exponent d) : volume (cell n a)≠⊤ := by
    rw [cell,Real.volume_pi_Ico]; exact ENNReal.prod_ne_top fun _ _ => ENNReal.ofReal_ne_top
  have finUnion : volume (⋃a∈A,cell n a)≠⊤ := (measure_biUnion_lt_top A.finite_toSet (fun a _ => (finite a).lt_top)).ne
  have upperUnion := measureReal_mono (μ:=volume) sub finUnion
  have cover := measureReal_biUnion_finset_le (μ:=volume) A (fun a => cell n a)
  simp only [cell_volume hn,sum_const,nsmul_eq_mul] at cover
  have changeScale : volume.real (c • S β r)=c^d*polyVolume β r := by
    simp [measureReal_def,Measure.addHaar_smul_of_nonneg volume cn,
      polyVolume,ENNReal.toReal_ofReal (pow_nonneg cn d)]
  rw [changeScale] at upperUnion
  exact upperUnion.trans cover

theorem signed_grid_limit (hd : 0<d) (β : Fin d→ℝ) {r : ℝ} (r0 : 0≤r) (r1 : r≤1) (V : ℕ→ℕ)
    (cv : Tendsto (fun n : ℕ => (V n:ℝ)/n) atTop (𝓝 r)) :
    Tendsto (fun n : ℕ => ((signedGrid β n (V n)).card:ℝ)*(1/(n:ℝ))^d) atTop (𝓝 (polyVolume β r)) := by
  apply tendsto_order.mpr
  refine ⟨fun y lt => ?_,fun y lt => upper β V cv lt⟩
  by_cases zero : polyVolume β r=0
  · rw [zero] at lt
    exact Eventually.of_forall fun _ => lt.trans_le (by positivity)
  have rp : 0<r := r0.lt_of_ne (fun eq => by
    apply zero
    let i : Fin d := ⟨0,hd⟩
    have sub : S β r ⊆ {x : Fin d→ℝ | x i=0} := fun x hx => le_antisymm ((S_subset_box β r hx).2 i |>.trans_eq eq.symm) (hx.1 i)
    have van : volume (S β r)=0 := measure_mono_null sub (Measure.pi_hyperplane (fun _ : Fin d => (volume : Measure ℝ)) i 0)
    simp [polyVolume,measureReal_def,van])
  have bn (i) : 0≤β i := by
    by_contra! neg
    apply zero
    have sub : S β r ⊆ S β 1 := fun _ h => ⟨h.1,h.2.1.trans r1,h.2.2⟩
    simp [polyVolume,measureReal_def,measure_mono_null sub (volume_zero_of_nonpos neg.le)]
  let c (m : ℕ) : ℝ := 1 - 1 / ((m:ℝ)+1)
  have lim : Tendsto c atTop (𝓝 1) := by simpa [c] using (tendsto_const_nhds (x:=(1:ℝ))).sub tendsto_one_div_add_atTop_nhds_zero_nat
  have scaled : Tendsto (fun m => (c m)^d*polyVolume β r) atTop (𝓝 (polyVolume β r)) := by
    simpa only [one_pow,one_mul] using ((lim.pow d).mul_const (polyVolume β r))
  obtain ⟨m,hm⟩ := (scaled.eventually_const_lt lt).exists
  have cn : 0≤c m := sub_nonneg.mpr ((div_le_one (by positivity : (0:ℝ)<m+1)).mpr (by linarith [Nat.cast_nonneg (α:=ℝ) m]))
  have c1 : c m<1 := sub_lt_self _ (by positivity)
  filter_upwards [eventually_gt_atTop (0:ℕ),cv.eventually_const_lt (show c m*r<r from mul_lt_of_lt_one_left rp c1)] with n hn room
  exact hm.trans_le (shrink_lower bn r1 cn c1.le hn room)

/-- The signed line tests have the predicted volume for every stopping-time sequence
whose visit fraction converges. -/
theorem signed_line_limit {K P L : Type*} [Field K] [Fintype P] (C : Configuration K P L d)
    (hd : 0<d) (z : P→ℝ) (positive : ∀p,0<z p) (o : P→ℕ) (p : P) (t : ℕ→ℕ)
    {r : ℝ} (r0 : 0≤r) (r1 : r≤1)
    (cv : Tendsto (fun n : ℕ => (visits n z o (t n) p:ℝ)/n) atTop (𝓝 r)) :
    Tendsto (fun n : ℕ => ((signedTests C n z o p (t n)).card:ℝ)*(1/(n:ℝ))^d) atTop (𝓝 (polyVolume (C.beta z p) r)) := by
  apply (signed_grid_limit hd (C.beta z p) r0 r1 _ cv).congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have same : signedGrid (C.beta z p) n (visits n z o (t n) p) = signedTests C n z o p (t n) := by
    ext a
    rw [signedTests_iff C hn z positive, signedGrid,mem_filter]
    refine ⟨And.right, fun h => ⟨?_,h⟩⟩
    have bound := h.2.2.1
    rw [norm_sum,div_le_one (Nat.cast_pos.mpr hn)] at bound
    exact mem_boundedExponents.mpr (Nat.cast_le.mp bound)
  rw [same]

end
end TightJoints.Lines
