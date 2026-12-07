import AlmostNets.LowerRegimes
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

namespace AlmostNets
open Filter Real Asymptotics
open scoped Topology

/-- For polynomially decreasing tolerances, the real subset parameter stays bounded. -/
theorem parameter_bounded (t : ℝ) (ht : 0<t) :
    ∀ᶠ d : ℕ in atTop, ∀ u : ℝ, 0<u → u≤t*log d →
      u≤(d:ℝ)/8 ∧ subsetParameter d u ≤ 4*t := by
  have hs := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ)<1/2)).bound (inv_pos.mpr ht)
  have hl := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ)<1)).bound (by positivity : 0<(8*t)⁻¹)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hs,tendsto_natCast_atTop_atTop.eventually hl,
      eventually_ge_atTop (2:ℕ)] with d hs hl hd
  have dr : 1<(d:ℝ) := by exact_mod_cast (show 1<d by omega)
  have dp := zero_lt_one.trans dr
  have lp := log_pos dr
  simp only [Real.norm_eq_abs,abs_of_nonneg lp.le,abs_of_nonneg (rpow_nonneg dp.le _),rpow_one,abs_of_nonneg dp.le] at hs hl
  have h1 : t*log d ≤ (d:ℝ)^(1/2:ℝ) := by
    calc
      _ ≤ t*(t⁻¹*(d:ℝ)^(1/2:ℝ)) := mul_le_mul_of_nonneg_left hs ht.le
      _ = _ := by field_simp
  have h2 : t*log d ≤ (d:ℝ)/8 := by
    calc
      _ ≤ t*((8*t)⁻¹*d) := mul_le_mul_of_nonneg_left hl ht.le
      _ = _ := by field_simp
  intro u up lu
  have logs := log_le_log up (lu.trans h1)
  rw [log_rpow dp] at logs
  refine ⟨lu.trans h2,?_⟩
  apply (div_le_iff₀ (by linarith : 0<log d-log u)).2
  nlinarith only [lu,mul_le_mul_of_nonneg_left logs ht.le]

/-- The third conclusion of Theorem 2, from the bounds of Lemma 4.
The comparison constant depends only on q, the polynomial exponent and the absolute rank constant. -/
theorem polynomial_regime_or_trivial (q : ℕ) (hq : 2≤q) (t C : ℝ) (ht : 0<t) (hC : 0<C)
    (m ε : ℕ → ℝ) (tol : ∀ᶠ d in atTop, 0<ε d ∧ ε d<1)
    (larger : (fun d : ℕ ↦ (d:ℝ)^(-t)) =o[atTop] ε)
    (nets : ∀ᶠ d in atTop, 0≤m d ∧ (RankBounds C (m d) (ε d) q d ∨ (1/32:ℝ)≤m d*(ε d)^2)) :
    ∃ c : ℝ, 0<c ∧ ∀ᶠ d in atTop, c/(ε d)^2 ≤ m d := by
  have qb : 1<(q:ℝ) := by exact_mod_cast (show 1<q by omega)
  let c := min (C*(q:ℝ)^(-8*t-2)) (1/32)
  refine ⟨c,lt_min (mul_pos hC (rpow_pos_of_pos (zero_lt_one.trans qb) _)) (by norm_num),?_⟩
  filter_upwards [tol,nets,larger.bound (by norm_num : (0:ℝ)<1),parameter_bounded t ht,
      eventually_ge_atTop (8:ℕ)] with d he hm heps hk hd
  have dp : 0<(d:ℝ) := by positivity
  obtain ⟨hm,rank|triv⟩ := hm
  case inr =>
    exact (div_le_iff₀ (sq_pos_of_pos he.1)).2 ((min_le_right ..).trans triv)
  have lb : (d:ℝ)^(-t)≤ε d := by
    simpa only [Real.norm_eq_abs,abs_of_nonneg (rpow_nonneg dp.le _),abs_of_nonneg he.1.le,one_mul] using heps
  have loglower := log_le_log (rpow_pos_of_pos dp _) lb
  rw [log_rpow dp] at loglower
  have u : 0<log (1/ε d) := log_pos ((lt_div_iff₀ he.1).2 (by simpa using he.2))
  have ub : log (1/ε d)≤t*log d := by rw [one_div,log_inv]; linarith
  obtain ⟨du,ku⟩ := hk _ u ub
  have band : exp (-(d:ℝ)/8) ≤ ε d := by
    rw [one_div,log_inv] at du
    apply (le_log_iff_exp_le he.1).1
    linarith
  have bd := middle_regime hd hq hC.le hm he.1 he.2 band rank
  apply (div_le_div_of_nonneg_right (min_le_left ..) (sq_nonneg _)).trans
  apply le_trans _ bd
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  apply mul_le_mul_of_nonneg_left _ hC.le
  apply rpow_le_rpow_of_exponent_le qb.le
  linarith

theorem polynomial_regime (q : ℕ) (hq : 2≤q) (t C : ℝ) (ht : 0<t) (hC : 0<C)
    (m ε : ℕ → ℝ) (tol : ∀ᶠ d in atTop, 0<ε d ∧ ε d<1)
    (larger : (fun d : ℕ ↦ (d:ℝ)^(-t)) =o[atTop] ε)
    (nets : ∀ᶠ d in atTop, 0≤m d ∧ RankBounds C (m d) (ε d) q d) :
    ∃ c : ℝ, 0<c ∧ ∀ᶠ d in atTop, c/(ε d)^2 ≤ m d :=
  polynomial_regime_or_trivial q hq t C ht hC m ε tol larger
    (nets.mono fun _ h => ⟨h.1,Or.inl h.2⟩)

/-- With logarithmic error cd the exponent in the final source display is exact. -/
theorem exponential_coefficient {d q : ℕ} (hd : 0<d) (hq : 2≤q) {c : ℝ} (hc : 0<c) (c1 : c<1) :
    (q:ℝ)^(-2*subsetParameter d (c*d)-2) / (exp (-c*d))^2 =
      (q:ℝ)^(-2:ℝ) * exp ((2*c*(1-2*log q/log (1/c)))*d) := by
  have dp : 0<(d:ℝ) := by positivity
  have qp : 0<(q:ℝ) := by positivity
  have lp : 0<log (1/c) := log_pos ((lt_div_iff₀ hc).2 (by simpa using c1))
  have den : log d-log (c*d) = log (1/c) := by
    rw [log_mul hc.ne' dp.ne',one_div,log_inv]; ring
  unfold subsetParameter
  rw [den,rpow_def_of_pos qp,rpow_def_of_pos qp,← exp_nat_mul,← exp_sub,← exp_add]
  congr 1
  push_cast
  field_simp
  ring

end AlmostNets
