import NearlyEven.ScalarBlocks
import NearlyEven.ScalarGap

namespace NearlyEven.Scalar
open Filter Real Finset EvenDegeneracy.Asymptotics
open scoped Topology
noncomputable section

theorem rate_bounds {n : ℕ} (h : 16≤n) : 1≤R n ∧ R n≤n := by
  have nn : 1≤(n:ℝ) := by exact_mod_cast (show 1≤n by omega)
  have pos := zero_lt_one.trans_le (one_le_L h)
  have ll : L n≤n := (log_le_self (log_nonneg nn)).trans (log_le_self (zero_le_one.trans nn))
  constructor
  · exact (one_le_div pos).mpr ll
  · exact (div_le_iff₀ pos).mpr (by nlinarith [mul_le_mul_of_nonneg_left (one_le_L h) (zero_le_one.trans nn)])

private theorem exponential_room {a d : ℝ} (ap : 0<a) (dp : 0<d) :
    ∀ᶠ n : ℕ in atTop, exp (-(d/n))+exp (-(a*R n))≤1 := by
  have e := exp_dominates_polynomial (by norm_num : (0:ℝ)<1/2) ap 2
  filter_upwards [e,rate_beats_power (by norm_num : (1/2:ℝ)<1) zero_lt_one,
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop (max d (2/d))] with n pow grow large
  rw [one_mul] at grow
  have dn := (le_max_left ..).trans large
  have np : 0<(n:ℝ) := dp.trans_le dn
  have nd : 2≤(n:ℝ)*d := (div_le_iff₀ dp).mp ((le_max_right ..).trans large)
  have ew : (n:ℝ)^2≤exp (a*R n) := pow.trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_left grow ap.le))
  let z := d/n
  have zp : 0<z := div_pos dp np
  have zo : z≤1 := (div_le_one np).mpr dn
  have h1 : exp (-z)≤1/(1+z) := by
    rw [exp_neg,←one_div]
    exact one_div_le_one_div_of_le (by positivity) (by linarith [add_one_le_exp z])
  have h2 : exp (-(a*R n))≤1/(n:ℝ)^2 := by
    rw [exp_neg,←one_div]
    exact one_div_le_one_div_of_le (by positivity) ew
  have h3 : 1/(n:ℝ)^2≤z/2 := by
    dsimp [z]
    field_simp
    exact nd
  have h4 : 1/(1+z)+z/2≤1 := by
    field_simp
    nlinarith only [mul_nonneg zp.le (sub_nonneg.mpr zo)]
  exact (add_le_add h1 (h2.trans h3)).trans h4

/-- Proposition 2.10. The additive error of Lemma 2.2 is paid for by one
extra block in the normalized exponent. -/
theorem proposition2_10 {f : ℕ→ℝ} {q : ℝ} (qp : 0<q) (ql : q<1)
    (unit : ∀n,0≤f n ∧ f n≤1) (rec : Recurrence f q) {n₀ : ℕ} (start : 16≤n₀) (base : ∀n≥n₀,f n<1) :
    ∃c : ℝ,0<c ∧ ∀n≥n₀,f n≤exp (-(c*(n:ℝ)/log (log n))) := by
  obtain ⟨d,dp,gap⟩ := proposition2_9 qp ql unit rec start base
  obtain ⟨a,ap,step⟩ := scalar_reduction qp ql rec n₀
  obtain ⟨N0,tail⟩ := eventually_atTop.mp (step.and (exponential_room ap dp))
  let N := max (max n₀ N0) ⌈d/a⌉₊
  let c := d/N
  have n0N : n₀≤N := (le_max_left ..).trans (le_max_left ..)
  have Np : 0<(N:ℝ) := Nat.cast_pos.mpr (by omega)
  have cp : 0<c := div_pos dp Np
  have ca : c≤a := by
    have h : d/a≤(N:ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right ..))
    exact (div_le_iff₀ Np).mpr (by simpa only [mul_comm] using (div_le_iff₀ ap).mp h)
  refine ⟨c,cp,?_⟩
  have law (n : ℕ) (hn : n₀≤n) : f n≤exp (-(c*R n)) := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      have nr := rate_bounds (start.trans hn)
      by_cases small : n≤N
      · have cost := mul_le_mul_of_nonneg_left (nr.2.trans (Nat.cast_le.mpr small)) cp.le
        have cancel : c*(N:ℝ)=d := div_mul_cancel₀ _ Np.ne'
        rw [cancel] at cost
        exact (gap n hn).trans (le_trans (by linarith : 1-d≤ -(c*R n)+1) (add_one_le_exp _))
      · have high : N0≤n := ((le_max_right ..).trans (le_max_left ..) : N0≤N).trans (le_of_not_ge small)
        obtain ⟨⟨m,b,bm,mp,mn,budget,upper⟩,room⟩ := tail n high
        have fm := pow_le_pow_left₀ (unit m).1 (ih m mn bm) b
        rw [←exp_nat_mul] at fm
        have t := mul_le_mul_of_nonneg_left budget cp.le
        have u : (f m)^b≤exp (-(c*R n))*exp (-(c*R m)) := by
          rw [←exp_add]
          exact fm.trans (exp_le_exp.mpr (by linarith only [t]))
        have v : exp (-(2*a*R n))≤exp (-(c*R n))*exp (-(a*R n)) := by
          rw [←exp_add]
          exact exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_right ca (zero_le_one.trans nr.1)])
        have divisor : d/n≤c := div_le_div_of_nonneg_left dp.le Np (Nat.cast_le.mpr (le_of_not_ge small))
        have room' : exp (-(c*R m))+exp (-(a*R n))≤1 := by
          apply le_trans _ room
          apply add_le_add_left
          exact exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_left (rate_bounds mp).1 cp.le])
        calc
          f n ≤ _ := upper
          _ ≤ _ := add_le_add u v
          _ = exp (-(c*R n))*(exp (-(c*R m))+exp (-(a*R n))) := (mul_add ..).symm
          _ ≤ _ := by simpa only [mul_one] using mul_le_mul_of_nonneg_left room' (exp_pos (-(c*R n))).le
  intro n hn
  simpa only [R,L,mul_div_assoc] using law n hn

end
end NearlyEven.Scalar
