import TightJoints.OrderedEntropy

namespace TightJoints.Multiplicity
open Finset Real
open scoped Classical
noncomputable section
variable {V I : Type*} [Fintype V] [Fintype I] (G : Finset (Finset V)) [Nonempty G]

private def equiprobable (_ : G) : ℝ := (G.card:ℝ)⁻¹

omit [Fintype V] in
private theorem equiprobable_prob : equiprobable G ∈ stdSimplex ℝ G := by
  have pos : 0<G.card := (Fintype.card_coe G) ▸ Fintype.card_pos
  refine ⟨fun _ => inv_nonneg.mpr (Nat.cast_nonneg _),?_⟩
  simp [equiprobable,pos.ne']

omit [Fintype V] in
private theorem positive_at (e : G) {v : V} (hv : v∈e.val) : 0<marginal G (equiprobable G) v := by
  have c : 0<G.card := (Fintype.card_coe G) ▸ Fintype.card_pos
  unfold marginal
  refine lt_of_lt_of_le (?_ : 0 < if v∈e.val then equiprobable G e else 0)
    (single_le_sum (f:=fun j : G => if v∈j.val then equiprobable G j else 0) ?_ (mem_univ e))
  · simp [hv,equiprobable,c]
  · intro f _; split <;> simp [equiprobable]

omit [Nonempty G] in
theorem marginal_expectation (μ : G→ℝ) (f : V→ℝ) :
    (∑ v,marginal G μ v*f v)=∑ e : G,μ e * ∑ v∈e.val,f v := by
  simp only [marginal,sum_mul,ite_mul,zero_mul]
  rw [sum_comm]
  simp only [←sum_filter,filter_mem_eq_inter,univ_inter,mul_sum]

variable (kind : V→I) (m : I→ℕ)

omit [Nonempty G] in
private theorem class_expectation {μ : G→ℝ} (prob : μ∈stdSimplex ℝ G)
    (num : ∀ e i,(block G kind e i).card=m i) (f : I→ℝ) :
    (∑ v,marginal G μ v*f (kind v))=∑ i,(m i:ℝ)*f i := by
  calc
    _ = ∑ i,∑ v∈univ.filter (fun v => kind v=i),marginal G μ v*f (kind v) :=
      (sum_fiberwise_of_maps_to (s:=univ) (fun v _ => mem_univ (kind v)) _).symm
    _ = ∑ i,∑ v∈univ.filter (fun v => kind v=i),marginal G μ v*f i := by
      apply sum_congr rfl; intro i _
      exact sum_congr rfl fun v hv => by rw [(mem_filter.mp hv).2]
    _ = _ := by simp only [←sum_mul,marginal_class G kind m num _ prob]

/-- The second inequality in Proposition 6.5. The log-cardinality of the
uniformly ordered colored edges is bounded by the sum of the coordinate
entropies. Keeping their prescribed class sizes gives the factorial factor. -/
theorem count_le_entropyMultiplicity (s : ℕ) (sp : 0<s) (mp : ∀ i,0<m i)
    (num : ∀ e i,(block G kind e i).card=m i) :
    ((G.card:ℝ)*∏ i,((m i).factorial:ℝ)/(m i:ℝ)^(m i)) ^ ((s:ℝ)⁻¹)
      ≤ entropyMultiplicity G s := by
  classical
  let μ := equiprobable G
  let w := marginal G μ
  let q (v : V) := w v/(m (kind v):ℝ)
  have prob := equiprobable_prob G
  have positive (i : I) : 0<(m i:ℝ) := Nat.cast_pos.mpr (mp i)
  have qp (v : V) : 0≤q v := div_nonneg (marginal_nonneg G prob v) (positive _).le
  have qseen (e : G) (v : V) (hv : v∈e.val) : 0<q v := div_pos (positive_at G e hv) (positive _)
  have norm (i : I) : (∑ v∈univ.filter (fun v => kind v=i),q v)=1 := by
    have eq (v) (hv : v∈univ.filter (fun v => kind v=i)) : q v=w v/(m i:ℝ) := by
      simp only [q,(mem_filter.mp hv).2]
    rw [sum_congr rfl eq]
    simp only [div_eq_mul_inv,←sum_mul]
    rw [show (∑ v∈univ.filter (fun v => kind v=i),w v)=(m i:ℝ) from marginal_class G kind m num i prob,
      mul_inv_cancel₀ (positive i).ne']
  have edge := ordered_entropy G kind m num q qp qseen norm
  have gc : (0:ℝ)<G.card := Nat.cast_pos.mpr ((Fintype.card_coe G) ▸ Fintype.card_pos)
  have moment := marginal_expectation G μ (fun v => log (q v))
  change (∑ v,w v*log (q v))=(∑ e : G,(G.card:ℝ)⁻¹*(∑ v∈e.val,log (q v))) at moment
  rw [←mul_sum] at moment
  have all := mul_le_mul_of_nonneg_left edge (inv_nonneg.mpr gc.le)
  rw [mul_add,←mul_assoc,inv_mul_cancel₀ gc.ne',one_mul,←moment,mul_zero] at all
  have part (v : V) :
      w v * log (q v) = -negMulLog (w v) - w v*log (m (kind v):ℝ) := by
    by_cases z : w v=0
    · simp [z,negMulLog_def]
    · simp only [q,log_div z (positive _).ne',negMulLog_def]
      ring
  have classSum := class_expectation G kind m prob num (fun i => log (m i:ℝ))
  change (∑ v,w v*log (m (kind v):ℝ))=_ at classSum
  simp only [part,sum_sub_distrib,sum_neg_distrib,classSum] at all
  apply le_trans _ (value_le G s prob)
  have fact (i : I) : (0:ℝ)<(m i).factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have positiveProduct : 0 < ∏ i,((m i).factorial:ℝ)/(m i:ℝ)^(m i) :=
    prod_pos fun i _ => div_pos (fact i) (pow_pos (positive i) _)
  apply (rpow_le_iff_le_log (mul_pos gc positiveProduct) (exp_pos _)).mpr
  change (s:ℝ)⁻¹ * log _ ≤ log (exp ((∑ v,negMulLog (w v))/s))
  rw [log_exp,inv_mul_eq_div,div_le_div_iff_of_pos_right (Nat.cast_pos.mpr sp)]
  have factors : (∏ i,((m i).factorial:ℝ)/(m i:ℝ)^(m i)) =
      (∏ i,((m i).factorial:ℝ))/(∏ i,(m i:ℝ)^(m i)) := prod_div_distrib _ _
  have pf : 0 < ∏ i,((m i).factorial:ℝ) := prod_pos fun i _ => fact i
  have pd : 0 < ∏ i,(m i:ℝ)^(m i) := prod_pos fun i _ => pow_pos (positive i) _
  rw [factors,mul_div_assoc',log_div (mul_pos gc pf).ne' pd.ne',log_prod (fun i _ => (pow_pos (positive i) _).ne')]
  simp only [log_pow]
  linarith

end
end TightJoints.Multiplicity
