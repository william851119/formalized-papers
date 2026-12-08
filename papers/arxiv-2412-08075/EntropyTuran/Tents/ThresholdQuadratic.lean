import EntropyTuran.Tents.ThresholdSum
import Mathlib.Analysis.SpecificLimits.Basic

namespace EntropyTuran.Tents
open Finset Real Filter
open scoped Topology
noncomputable section

/-- The least r ≥ k satisfying (A.1) when s = k−d. -/
def smallestRadius (d k : ℕ) := sInf {r : ℕ | k ≤ r ∧ thresholdSum r (k-d) ≤ d}

private theorem radius_bounds {k d : ℕ} (hd : 0<d) (dk : d<k) :
    let s := ((k-d:ℕ):ℝ)
    let t := s*(s-1)/(2*d)
    k ≤ smallestRadius d k ∧ thresholdSum (smallestRadius d k) (k-d) ≤ d ∧
    t ≤ (smallestRadius d k:ℝ) ∧ (smallestRadius d k:ℝ) ≤ k+1+t := by
  let s := k-d
  let t := (s:ℝ)*(s-1)/(2*d)
  let R := k+⌈t⌉₊
  have sp : 1≤s := Nat.sub_pos_of_lt dk
  have dp : (0:ℝ)<d := Nat.cast_pos.mpr hd
  have s1 : (1:ℝ)≤s := by exact_mod_cast sp
  have tp : 0≤t := div_nonneg (mul_nonneg (Nat.cast_nonneg s) (sub_nonneg.mpr s1)) (by positivity)
  have sr : s≤R := (Nat.sub_le k d).trans (Nat.le_add_right ..)
  have cand : k≤R ∧ thresholdSum R s ≤ d := by
    refine ⟨Nat.le_add_right ..,?_⟩
    have up := threshold_upper sp sr
    have tBound : t≤(R:ℝ)-s+1 := by
      have sk : (s:ℝ)≤k := by exact_mod_cast Nat.sub_le k d
      dsimp [R]
      push_cast
      linarith [Nat.le_ceil t]
    have h := (div_le_iff₀ (show (0:ℝ)<2*d by positivity)).mp tBound
    have pos : 0<2*((R:ℝ)-s+1) := by
      have hsr : (s:ℝ)≤R := by exact_mod_cast sr
      linarith
    exact le_of_mul_le_mul_left (up.trans (by nlinarith only [h])) pos
  let radii := {r : ℕ | k≤r ∧ thresholdSum r s ≤ d}
  have nonempty : radii.Nonempty := ⟨R,cand⟩
  have rGood : k ≤ smallestRadius d k ∧ thresholdSum (smallestRadius d k) s ≤ d :=
    Nat.sInf_mem nonempty
  have rLe : smallestRadius d k ≤ R := Nat.sInf_le (s:=radii) cand
  refine ⟨rGood.1,rGood.2,?_,?_⟩
  · have lower := threshold_lower sp ((Nat.sub_le k d).trans rGood.1)
    have cmp := mul_le_mul_of_nonneg_left rGood.2 (show 0≤2*(smallestRadius d k:ℝ) by positivity)
    apply (div_le_iff₀ (show (0:ℝ)<2*d by positivity)).mpr
    nlinarith only [lower,cmp]
  · have upper : (smallestRadius d k:ℝ) ≤ k+((⌈t⌉₊:ℕ):ℝ) := by exact_mod_cast rLe
    change _ ≤ (k:ℝ)+1+t
    linarith [Nat.ceil_lt_add_one tp]

theorem smallestRadius_spec {d k : ℕ} (hd : 0<d) (dk : d<k) :
    IsLeast {r : ℕ | k≤r ∧ thresholdSum r (k-d)≤d} (smallestRadius d k) :=
  ⟨⟨(radius_bounds hd dk).1,(radius_bounds hd dk).2.1⟩,fun _ hr => Nat.sInf_le hr⟩

/-- Proposition A.3. Squeezing the sum in (A.1) between its two endpoint
denominators bounds the least radius to within k+1 of s(s−1)/(2d). -/
theorem propositionA_3 {d : ℕ} (hd : 0<d) :
    Tendsto (fun k : ℕ => (smallestRadius d k:ℝ)/(k:ℝ)^2) atTop (𝓝 (1/(2*d:ℝ))) := by
  let t (k : ℕ) := (((k:ℝ)-d)*((k:ℝ)-d-1))/(2*d)
  let inv (n : ℕ) := 1/(n:ℝ)
  have zero : Tendsto inv atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  have shifted (a : ℝ) : Tendsto (fun n : ℕ => 1-a*inv n) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x:=(1:ℝ))).sub (zero.const_mul a)
  have low : Tendsto (fun n => t n/(n:ℝ)^2) atTop (𝓝 (1/(2*d:ℝ))) := by
    have lim := ((shifted d).mul (shifted ((d:ℝ)+1))).div_const (2*d:ℝ)
    apply (show Tendsto (fun n : ℕ => (1-(d:ℝ)*inv n)*(1-((d:ℝ)+1)*inv n)/(2*d))
      atTop (𝓝 (1/(2*d:ℝ))) by simpa using lim).congr'
    filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    have p : (n:ℝ)≠0 := (Nat.cast_pos.mpr hn).ne'
    dsimp [inv,t]
    field_simp
    ring
  have extra : Tendsto (fun n : ℕ => ((n:ℝ)+1)/(n:ℝ)^2) atTop (𝓝 0) := by
    apply (show Tendsto (fun n => inv n + inv n^2) atTop (𝓝 0) by simpa using zero.add (zero.pow 2)).congr'
    filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    have p : (n:ℝ)≠0 := (Nat.cast_pos.mpr hn).ne'
    dsimp [inv]
    field_simp
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' low (show Tendsto
    (fun n : ℕ => ((n:ℝ)+1)/(n:ℝ)^2+t n/(n:ℝ)^2) atTop (𝓝 (1/(2*d:ℝ))) by simpa using extra.add low)
  · filter_upwards [eventually_gt_atTop d] with k hk
    have h := (radius_bounds hd hk).2.2.1
    rw [Nat.cast_sub hk.le] at h
    exact div_le_div_of_nonneg_right h (sq_nonneg _)
  · filter_upwards [eventually_gt_atTop d] with k hk
    have h := (radius_bounds hd hk).2.2.2
    rw [Nat.cast_sub hk.le] at h
    rw [←add_div]
    exact div_le_div_of_nonneg_right h (sq_nonneg _)

end
end EntropyTuran.Tents
