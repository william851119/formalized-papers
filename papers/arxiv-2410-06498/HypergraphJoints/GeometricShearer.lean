import HypergraphJoints.Sampling
import HypergraphJoints.Allocation

namespace HypergraphJoints.Pattern
open CliquePowers.Entropy Finset Real
open scoped Classical
noncomputable section
variable {d r : ℕ} {K P Ω : Type*} [Field K] [Fintype P] [Fintype Ω]
    {H : Pattern d r} {L : Fin r → Type*} [∀ i, Fintype (L i)] (C : Configuration K H P L)
    {w : H.Edge → ℝ} (hw : H.Covers w) (hd : 0 < d)

private theorem log_weight (μ : Law Ω) (pt : Ω → P) :
    (∑ a, μ.mass a * log ((push μ pt).mass (pt a) / d.factorial)) =
      -nats (push μ pt) - log (d.factorial : ℝ) := by
  have each (a : Ω) : μ.mass a * log ((push μ pt).mass (pt a) / d.factorial) =
      μ.mass a * log ((push μ pt).mass (pt a)) - μ.mass a * log (d.factorial : ℝ) := by
    rcases (μ.nonneg a).eq_or_lt with z|hp
    · simp [←z]
    · rw [log_div (push_mass_pos_of μ pt hp).ne' (by positivity), mul_sub]
  simp_rw [each]
  rw [sum_sub_distrib, ←sum_mul, μ.total, one_mul, nats_push, neg_neg]

include hd in
private theorem projection_bound (μ : Law Ω) (pt : Ω → P) (T : Ω → H.Tuple L)
    (valid : ∀ a, 0 < μ.mass a → H.Forms L C.flat (C.point (pt a)) (T a))
    {b : P → (i : Fin r) → L i → ℝ}
    (A : Allocates C w (fun p => (push μ pt).mass p / d.factorial) b) (i : Fin r) :
    H.subtotal w i * (given (H.sample hw μ i) (fun z => pt z.1) (H.observation T i) +
      log ((H.dim i).factorial : ℝ)) ≤
      -(H.subtotal w i * ∑ z, (H.sample hw μ i).mass z * log (b (pt z.1) i (H.observation T i z))) := by
  rcases (H.subtotal_nonneg hw i).eq_or_lt with z|hi
  · simp [←z]
  have positive (z : Ω × H.Class i) (hz : 0 < (H.sample hw μ i).mass z) :
      0 < b (pt z.1) i (H.observation T i z) := by
    have both : 0 < μ.mass z.1 ∧ 0 < (H.edgeLaw hw i).mass z.2 := by
      rcases mul_pos_iff.mp hz with both | both
      · exact both
      · exact ((μ.nonneg z.1).not_gt both.1).elim
    have wp : 0 < w ⟨i,z.2⟩ := (H.subtotal_mass hw i z.2) ▸ mul_pos hi both.2
    exact A.positive hw hd (valid z.1 both.1)
      (div_pos (push_mass_pos_of μ pt both.1) (by positivity)) ⟨i,z.2⟩ wp
  have row := conditional_log_bound (H.sample hw μ i) (H.observation T i) (fun z => pt z.1)
    (fun l p => b p i l) (inv_pos.mpr (by positivity : 0 < ((H.dim i).factorial : ℝ)))
    (fun l p => A.nonneg p i l) (A.flat i) positive
  rw [log_inv, sub_neg_eq_add] at row
  simpa only [mul_neg] using mul_le_mul_of_nonneg_left row hi.le

include hd in
/-- Section 3, natural-log form of geometric Shearer. The joint and its witnessing
tuple may have any joint distribution. The color experiment samples its own edge
independently of that distribution. -/
theorem geometricShearer_of_allocation (key : KeyInequality C w) (μ : Law Ω) (pt : Ω → P)
    (T : Ω → H.Tuple L)
    (valid : ∀ a, 0 < μ.mass a → H.Forms L C.flat (C.point (pt a)) (T a)) :
    nats (push μ pt) +
      (∑ i, H.subtotal w i * (given (H.sample hw μ i) (H.observation T i) (fun z => pt z.1) -
        nats (H.edgeLaw hw i))) ≤
      (∑ i, H.subtotal w i * nats (push (H.sample hw μ i) (H.observation T i))) +
        log (H.jointConstant w) := by
  let W (p : P) := (push μ pt).mass p / d.factorial
  obtain ⟨b,A⟩ := key W (fun p => div_nonneg ((push μ pt).nonneg p) (by positivity))
    (by simp [W, ←sum_div, (push μ pt).total, one_div])
  let g (a : Ω) (e : H.Edge) := log (b (pt a) e.1 (T a e))
  have row (a : Ω) : μ.mass a * ((H.total w - 1) * log (W (pt a))) ≤
      μ.mass a * ∑ e, w e * g a e := by
    rcases (μ.nonneg a).eq_or_lt with z|hp
    · simp [←z]
    · exact mul_le_mul_of_nonneg_left (A.log_joint hw hd (valid a hp)
        (div_pos (push_mass_pos_of μ pt hp) (by positivity))) hp.le
  have joint := sum_le_sum (s := (univ : Finset Ω)) (fun a _ => row a)
  have weights : (∑ a, μ.mass a * ((H.total w - 1) * log (W (pt a)))) =
      (H.total w - 1) * (-nats (push μ pt) - log (d.factorial : ℝ)) := by
    rw [←log_weight (d := d) μ pt, Finset.mul_sum]
    exact sum_congr rfl fun a _ => by dsimp [W]; ring
  rw [weights, ←H.weighted_sample_sum hw μ g] at joint
  have summed := sum_le_sum (s := (univ : Finset (Fin r)))
    (fun i _ => projection_bound C hw hd μ pt T valid A i)
  rw [sum_neg_distrib] at summed
  have combine : (∑ i, H.subtotal w i *
      (given (H.sample hw μ i) (fun z => pt z.1) (H.observation T i) +
        log ((H.dim i).factorial : ℝ))) ≤
      -((H.total w - 1) * (-nats (push μ pt) - log (d.factorial : ℝ))) :=
    summed.trans (neg_le_neg joint)
  have symm (i : Fin r) := conditional_swap (H.sample hw μ i)
    (fun z => pt z.1) (H.observation T i)
  simp_rw [symm, H.sample_point hw] at combine
  simp only [mul_add, mul_sub, sum_add_distrib, sum_sub_distrib, ←sum_mul,
    H.sum_subtotal] at combine
  rw [H.log_constant hw]
  simp only [mul_sub, sum_sub_distrib]
  linarith

include hd in
/-- The deduction of Theorem 1.15 in the paper's entropy units. -/
theorem theorem1_15_of_key (key : KeyInequality C w) (μ : Law Ω) (pt : Ω → P)
    (T : Ω → H.Tuple L)
    (valid : ∀ a, 0 < μ.mass a → H.Forms L C.flat (C.point (pt a)) (T a)) :
    bits (push μ pt) +
      (∑ i, H.subtotal w i * (given (H.sample hw μ i) (H.observation T i) (fun z => pt z.1) /
        log 2 - bits (H.edgeLaw hw i))) ≤
      (∑ i, H.subtotal w i * bits (push (H.sample hw μ i) (H.observation T i))) +
        log (H.jointConstant w) / log 2 := by
  simp only [bits, ←sub_div, ←mul_div_assoc, ←sum_div, ←add_div]
  exact div_le_div_of_nonneg_right (geometricShearer_of_allocation C hw hd key μ pt T valid)
    (log_nonneg (by norm_num))

end
end HypergraphJoints.Pattern
