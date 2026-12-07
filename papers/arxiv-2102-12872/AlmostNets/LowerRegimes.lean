import AlmostNets.LowerParameters

namespace AlmostNets
open Real

/-- Quantitative inequality furnished by Lemma 4, for every admissible integer subset size. -/
def RankBounds (C m ε : ℝ) (q d : ℕ) : Prop :=
  ∀ k : ℕ, 1 ≤ k → 2*k ≤ d → 1/sqrt (d.choose k) ≤ 2*ε →
    C*log (d.choose k) ≤ m*(q:ℝ)^(2*k)*ε^2*log (1/ε)

theorem first_regime {q d : ℕ} {C m ε : ℝ} (hd : 2≤d) (hq : 2≤q)
    (he : 0<ε) (small : ε<1) (level : 1/(2*sqrt d) ≤ ε) (rank : RankBounds C m ε q d) :
    C*log d / ((q:ℝ)^2*ε^2*log (1/ε)) ≤ m := by
  have ds : 0 < sqrt (d:ℝ) := sqrt_pos.mpr (by positivity)
  have room : 1/sqrt (d:ℝ) ≤ 2*ε := by
    rw [div_le_iff₀ (by positivity : 0 < 2*sqrt (d:ℝ))] at level
    apply (div_le_iff₀ ds).2
    linarith
  have hz := rank 1 (by decide) (by omega) (by simpa using room)
  simp only [Nat.choose_one_right,mul_one] at hz
  have lp : 0<log (1/ε) := log_pos ((lt_div_iff₀ he).2 (by simpa using small))
  apply (div_le_iff₀ (by positivity)).2
  linarith only [hz]

theorem middle_regime {q d : ℕ} {C m ε : ℝ} (hd : 8≤d) (hq : 2≤q)
    (hC : 0≤C) (hm : 0≤m) (he : 0<ε) (small : ε<1)
    (band : exp (-(d:ℝ)/8) ≤ ε) (rank : RankBounds C m ε q d) :
    let k := subsetParameter d (log (1/ε))
    C * (q:ℝ)^(-2*k-2) / ε^2 ≤ m := by
  let u := log (1/ε)
  let k := subsetParameter d u
  let K := ⌈k⌉₊
  change C * (q:ℝ)^(-2*k-2) / ε^2 ≤ m
  have u0 : 0<u := log_pos ((lt_div_iff₀ he).2 (by simpa using small))
  have upper : u≤(d:ℝ)/8 := by
    have h := log_le_log (exp_pos _) band
    rw [log_exp] at h
    change log (1/ε) ≤ _
    rw [one_div,log_inv]; linarith
  obtain ⟨K1,room,degree⟩ := rounded_parameter d u hd u0 upper
  change 1≤K at K1
  change 2*K≤d at room
  change 2*u ≤ log (d.choose K) at degree
  have cp : 0 < (d.choose K:ℝ) := by exact_mod_cast Nat.choose_pos (by omega : K≤d)
  have rt : (1/ε)^2 ≤ (d.choose K:ℝ) := by
    have hh := exp_le_exp.mpr degree
    rw [two_mul,exp_add,exp_log cp] at hh
    have eu : exp u=1/ε := exp_log (by positivity)
    simpa only [eu,pow_two] using hh
  have ep : 1/ε ≤ sqrt (d.choose K) := (le_sqrt (by positivity) cp.le).2 rt
  have pass : 1/sqrt (d.choose K) ≤ 2*ε := by
    apply le_trans _ (show ε≤2*ε by linarith)
    apply (div_le_iff₀ (sqrt_pos.mpr cp)).2
    have h := (div_le_iff₀ he).1 ep
    linarith
  have result := rank K K1 room pass
  change C*log (d.choose K) ≤ m*(q:ℝ)^(2*K)*ε^2*u at result
  have bound : C ≤ m*(q:ℝ)^(2*K)*ε^2 := by
    have foo := mul_le_mul_of_nonneg_left degree hC
    apply (mul_le_mul_iff_left₀ u0).mp
    nlinarith only [foo,result,mul_nonneg hC u0.le]
  have kpos : 0≤k := (Nat.ceil_pos.mp (show 0<K from K1)).le
  have ceil := Nat.ceil_lt_add_one kpos
  have qpos : 1<(q:ℝ) := by exact_mod_cast (show 1<q by omega)
  have powcomp : (q:ℝ)^(2*K) ≤ (q:ℝ)^(2*k+2) := by
    rw [← rpow_natCast]
    apply rpow_le_rpow_of_exponent_le qpos.le
    push_cast
    linarith
  have bound' := bound.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left powcomp hm) (sq_nonneg ε))
  have pwpos := rpow_pos_of_pos (zero_lt_one.trans qpos) (2*k+2)
  rw [show -2*k-2=-(2*k+2) by ring,rpow_neg (by positivity),← div_eq_mul_inv,div_div]
  apply (div_le_iff₀ (by positivity)).2
  linarith only [bound']

end AlmostNets
