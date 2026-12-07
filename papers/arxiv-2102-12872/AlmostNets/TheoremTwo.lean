import AlmostNets.Lower
import AlmostNets.AsymptoticRegimes

namespace AlmostNets
open Filter Real Asymptotics
open scoped Topology

noncomputable def lowerConstant : ℝ := log 2/512

theorem lowerConstant_pos : 0<lowerConstant := div_pos (log_pos (by norm_num)) (by norm_num)

theorem net_rank_bounds {q d n : ℕ} {m ε : ℝ} {P : Finset (Point d)}
    (net : IsAlmostNet q n m ε P) (hq : 2≤q) (hn : d≤n)
    (hm : 0<m) (he : 0<ε) (small : ε<1/4) : RankBounds lowerConstant m ε q d := by
  intro k k1 kd pass
  have dp : 0<(d.choose k:ℝ) := by exact_mod_cast Nat.choose_pos (by omega : k≤d)
  have h := (div_le_iff₀ (sqrt_pos.mpr dp)).mp pass
  have hs : 1 ≤ (2*ε*sqrt (d.choose k))^2 := by nlinarith only [h,sq_nonneg (2*ε*sqrt (d.choose k)-1)]
  rw [mul_pow,sq_sqrt dp.le] at hs
  simpa only [lowerConstant,mul_assoc] using lemma_four net hq hm he small k1 kd (kd.trans hn) (by linarith only [hs])

/-- Theorem 2, first regime under the level and error assumptions of its proof. -/
theorem theorem_two_first {q d n : ℕ} {m ε : ℝ} {P : Finset (Point d)}
    (net : IsAlmostNet q n m ε P) (hq : 2≤q) (hd : 2≤d) (hn : d≤n)
    (hm : 0<m) (he : 0<ε) (small : ε<1/4) (wide : 1/(2*sqrt d)≤ε) :
    lowerConstant*log d/((q:ℝ)^2*ε^2*log (1/ε)) ≤ m :=
  first_regime hd hq he (by linarith) wide (net_rank_bounds net hq hn hm he small)

/-- Theorem 2, middle regime. The conclusion remains valid across the upper end
of this regime as long as the hypotheses of the rank lemma hold. -/
theorem theorem_two_middle {q d n : ℕ} {m ε : ℝ} {P : Finset (Point d)}
    (net : IsAlmostNet q n m ε P) (hq : 2≤q) (hn : d≤n)
    (hm : 0<m) (he : 0<ε) (small : ε<1/4) (band : exp (-(d:ℝ)/8)≤ε) :
    let k := subsetParameter d (log (1/ε))
    lowerConstant*(q:ℝ)^(-2*k-2)/ε^2 ≤ m := by
  have du := log_le_log (exp_pos _) band
  have neg : log ε < -1 := by
    apply (log_lt_iff_lt_exp he).2
    rw [exp_neg]
    exact small.trans (by rw [inv_eq_one_div]; exact one_div_lt_one_div_of_lt (exp_pos _) (exp_one_lt_three.trans (by norm_num)))
  rw [log_exp] at du
  have eight : 8≤(d:ℝ) := by linarith
  exact middle_regime (by exact_mod_cast eight) hq lowerConstant_pos.le hm.le he (by linarith) band (net_rank_bounds net hq hn hm he small)

/-- Every level has a test box. For error below one and positive multiplicity,
its positive integral occupancy forces the multiplicity to exceed one half. -/
theorem net_multiplicity_half {q d n : ℕ} {m ε : ℝ} {P : Finset (Point d)}
    (net : IsAlmostNet q n m ε P) (hq : 0<q) (hd : 0<d) (hm : 0<m) (small : ε<1) : 1/2<m := by
  let j : Fin d := ⟨0,hd⟩
  let B := prefixBox hq j n
  obtain ⟨lo,hi⟩ := net.boxes B (prefixBox_level hq j n)
  have pos : (0:ℝ)<B.count P := (mul_pos (sub_pos.mpr small) hm).trans_le lo
  have one : (1:ℝ)≤B.count P := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (by exact_mod_cast pos.ne')
  nlinarith only [one,hi,mul_pos (sub_pos.mpr small) hm]

/-- Theorem 2, polynomial-error consequence as d tends to infinity. -/
theorem theorem_two_polynomial (q : ℕ) (hq : 2≤q) (t : ℝ) (ht : 0<t)
    (n : ℕ → ℕ) (m ε : ℕ → ℝ) (P : (d : ℕ) → Finset (Point d))
    (nets : ∀ᶠ d in atTop, IsAlmostNet q (n d) (m d) (ε d) (P d) ∧
        d≤n d ∧ 0<m d ∧ 0<ε d ∧ ε d<1)
    (larger : (fun d : ℕ ↦ (d:ℝ)^(-t)) =o[atTop] ε) :
    ∃ c : ℝ, 0<c ∧ ∀ᶠ d in atTop, c/(ε d)^2 ≤ m d := by
  refine polynomial_regime_or_trivial q hq t lowerConstant ht lowerConstant_pos m ε ?_ larger ?_
  · filter_upwards [nets] with d ⟨net,hn,hm,he,small⟩
    exact ⟨he,small⟩
  · filter_upwards [nets,eventually_ge_atTop (1:ℕ)] with d ⟨net,hn,hm,he,small⟩ hd
    refine ⟨hm.le,?_⟩
    by_cases tiny : ε d<1/4
    · exact Or.inl (net_rank_bounds net hq hn hm he tiny)
    · apply Or.inr
      have half := net_multiplicity_half net (by omega) (by omega) hm small
      have square : (1/4:ℝ)^2≤(ε d)^2 := by nlinarith only [mul_nonneg (sub_nonneg.mpr (le_of_not_gt tiny)) (by linarith only [he] : 0≤ε d+1/4)]
      exact (by norm_num : (1/32:ℝ)=(1/2)*(1/4)^2) ▸
        mul_le_mul half.le square (by norm_num) hm.le

/-- Theorem 2, exponential consequence, including zero-error nets. -/
theorem theorem_two_exponential (q : ℕ) (hq : 2≤q) (c : ℝ)
    (hc : 0<c) (cutoff : c<min (1/8) (1/(q:ℝ)^2))
    (n : ℕ → ℕ) (m ε : ℕ → ℝ) (P : (d : ℕ) → Finset (Point d))
    (nets : ∀ᶠ d in atTop, IsAlmostNet q (n d) (m d) (ε d) (P d) ∧
        d≤n d ∧ 0<m d ∧ 0≤ε d)
    (tiny : ε =o[atTop] fun d : ℕ ↦ exp (-c*d)) :
    let rate := 2*c*(1-2*log q/log (1/c))
    0<rate ∧ ∀ᶠ d : ℕ in atTop, lowerConstant*(q:ℝ)^(-2:ℝ)*exp (rate*d) ≤ m d := by
  have qpos : 0<(q:ℝ) := by positivity
  have h1 := lt_min_iff.mp cutoff
  have csmall : c<1 := by linarith
  have shifted : 2*log q < log (1/c) := by
    have h := h1.2
    have qsq := sq_pos_of_pos qpos
    have ineq : (q:ℝ)^2 < 1/c := (lt_div_iff₀ hc).2 (by linarith only [(lt_div_iff₀ qsq).1 h])
    simpa only [log_pow,Nat.cast_ofNat] using log_lt_log qsq ineq
  have lpos := log_pos ((lt_div_iff₀ hc).2 (by simpa using csmall))
  refine ⟨mul_pos (by positivity) (sub_pos.mpr ((div_lt_one lpos).2 shifted)),?_⟩
  have negexp : Tendsto (fun d : ℕ ↦ exp (-c*d)) atTop (𝓝 0) := by
    have h := tendsto_exp_neg_atTop_nhds_zero.comp ((tendsto_const_mul_atTop_of_pos hc).2 (tendsto_natCast_atTop_atTop (R:=ℝ)))
    simpa only [Function.comp_def,neg_mul] using h
  filter_upwards [nets,tiny.bound (by norm_num : (0:ℝ)<1),negexp.eventually_lt_const (by norm_num : (0:ℝ)<1/4),eventually_ge_atTop (8:ℕ)] with d ⟨net,hn,hm,he⟩ tiny small hd
  have lo : ε d ≤ exp (-c*d) := by simpa only [Real.norm_eq_abs,abs_of_nonneg he,abs_of_pos (exp_pos _),one_mul] using tiny
  have band : exp (-(d:ℝ)/8) ≤ exp (-c*d) := exp_le_exp.mpr (by nlinarith only [mul_nonneg (by linarith only [h1.1] : 0≤1/8-c) (by positivity : 0≤(d:ℝ))])
  have b := theorem_two_middle (net.mono hm.le lo) hq hn hm (exp_pos _) small band
  dsimp only at b
  have hu : log (1 / exp (-c*d))=c*d := by rw [one_div,log_inv,log_exp]; ring
  rw [hu] at b
  calc
    _ = lowerConstant * ((q:ℝ)^(-2*subsetParameter d (c*d)-2)/(exp (-c*d))^2) := by
      rw [exponential_coefficient (by omega) hq hc csmall]; ring
    _ ≤ _ := by simpa only [mul_div_assoc,neg_mul] using b

end AlmostNets
