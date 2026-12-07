import AlmostNets.RadixDegree
import Mathlib.Analysis.Complex.ExponentialBounds

namespace AlmostNets
open Real
noncomputable section

def boxEntropy (q d : ℕ) : ℝ := d*log ((d:ℝ)*q)
def theoremOneError (q d m : ℕ) : ℝ := 10*sqrt (boxEntropy q d/m)

private theorem entropy_ge_one {q d : ℕ} (hq : 2≤q) (hd : 2≤d) : 1 ≤ boxEntropy q d := by
  have qr : 2≤(q:ℝ) := by exact_mod_cast hq
  have dr : 2≤(d:ℝ) := by exact_mod_cast hd
  have four : 4≤(d:ℝ)*q := by nlinarith only [mul_le_mul dr qr (by norm_num : (0:ℝ)≤2) (by positivity)]
  have l : 1≤log ((d:ℝ)*q) := (le_log_iff_exp_le (by positivity)).2 (exp_one_lt_three.le.trans (by linarith))
  unfold boxEntropy
  nlinarith [mul_nonneg (by linarith : 0≤(d:ℝ)-1) (sub_nonneg.mpr l)]

theorem sampling_cost {q d : ℕ} (hq : 2≤q) (hd : 2≤d) :
    33*(d:ℝ)*radixDegree q d*log q ≤ 99*boxEntropy q d := by
  have bound := radix_degree_log q d hq hd
  have logd : 0≤log (d:ℝ) := log_nonneg (by exact_mod_cast (show 1≤d by omega))
  have scaled := mul_le_mul_of_nonneg_left bound (by positivity : 0≤33*(d:ℝ))
  unfold boxEntropy
  rw [log_mul (by positivity) (by positivity)]
  nlinarith only [scaled,mul_nonneg (by positivity : 0≤(d:ℝ)) logd]

/-- The error in (1) meets the sampling threshold, including equality at one half. -/
theorem theoremOneError_spec {q d m : ℕ} (hq : 2≤q) (hd : 2≤d)
    (large : 400*boxEntropy q d ≤ (m:ℝ)) :
    0<theoremOneError q d m ∧ theoremOneError q d m≤1/2 ∧
      33*(d:ℝ)*radixDegree q d*log q ≤ (m:ℝ)*theoremOneError q d m^2 := by
  have ent := entropy_ge_one hq hd
  have mp : 0<(m:ℝ) := by linarith
  have bp : 0<boxEntropy q d / m := div_pos (by linarith) mp
  have sq := sq_sqrt bp.le
  have prod : (boxEntropy q d/(m:ℝ))*m=boxEntropy q d := div_mul_cancel₀ _ mp.ne'
  have frac : boxEntropy q d/(m:ℝ) ≤ 1/400 := (div_le_iff₀ mp).2 (by linarith)
  unfold theoremOneError
  refine ⟨by positivity,by nlinarith only [sq,frac,sqrt_nonneg (boxEntropy q d/(m:ℝ))],?_⟩
  have identity : (m:ℝ)*(10*sqrt (boxEntropy q d/(m:ℝ)))^2 = 100*boxEntropy q d := by
    rw [mul_pow,sq]; nlinarith only [prod]
  rw [identity]
  linarith [sampling_cost hq hd]

/-- Rounding down preserves the explicit 100 in the arbitrary-size corollary. -/
theorem rounded_multiplicity {q d : ℕ} (hq : 2≤q) (hd : 2≤d) {ε : ℝ}
    (he : 0<ε) (small : ε≤1/2) :
    ∃ m : ℕ, 0<m ∧ (m:ℝ) ≤ 100*boxEntropy q d/ε^2 ∧
      33*(d:ℝ)*radixDegree q d*log q ≤ (m:ℝ)*ε^2 := by
  have B := entropy_ge_one hq hd
  let x := 100*boxEntropy q d/ε^2
  have square : 0<ε^2 := by positivity
  have upper : ε^2 ≤ 1 := by nlinarith [mul_nonneg he.le (by linarith : 0≤1-ε)]
  have xp : 0≤x := div_nonneg (by linarith) square.le
  have ident : x*ε^2 = 100*boxEntropy q d := div_mul_cancel₀ _ square.ne'
  have trunc := mul_lt_mul_of_pos_right (Nat.lt_floor_add_one x) square
  have cost := sampling_cost hq hd
  refine ⟨⌊x⌋₊,?_,Nat.floor_le xp,?_⟩
  · by_contra! h
    have z : ⌊x⌋₊=0 := by omega
    rw [z,Nat.cast_zero] at trunc
    nlinarith
  · nlinarith

theorem exact_net_multiplier {q d : ℕ} (hq : 2≤q) (hd : 2≤d) :
    q^(2*d*radixDegree q d) ≤ d^(4*d)*q^(6*d) := by
  have leftp : 0<(q:ℝ)^(2*d*radixDegree q d) := by positivity
  have rightp : 0<(d:ℝ)^(4*d)*(q:ℝ)^(6*d) := by positivity
  have h := mul_le_mul_of_nonneg_left (radix_degree_log q d hq hd) (by positivity : 0≤2*(d:ℝ))
  have bound : (q:ℝ)^(2*d*radixDegree q d) ≤ (d:ℝ)^(4*d)*(q:ℝ)^(6*d) := by
    apply (log_le_log_iff leftp rightp).1
    rw [log_mul (by positivity) (by positivity)]
    simp only [log_pow,Nat.cast_mul,Nat.cast_ofNat]
    linarith only [h]
  exact_mod_cast bound

end
end AlmostNets
