import EvenDegeneracy.Completion
import Mathlib.Topology.Order.LiminfLimsup

namespace EvenDegeneracy.Recurrence
open Filter Real Finset
open scoped Topology
noncomputable section

/-- Choose a maximizing predecessor from the interval in (5.5).
Its relative size tends to one quarter. -/
def QuarterRecurrence (f : ℕ → ℝ) (a : ℝ) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∃ g : ℕ → ℕ,
    Tendsto (fun n : ℕ => (g n : ℝ)/n) atTop (𝓝 (1/4)) ∧
    ∀ᶠ n : ℕ in atTop, (1-exp (-(K*(n:ℝ)^a)))*(1-f (g n)^2) ≤ 1-f n

theorem scale_bounds {g : ℕ → ℕ}
    (quarter : Tendsto (fun n : ℕ => (g n:ℝ)/n) atTop (𝓝 (1/4))) :
    Tendsto g atTop atTop ∧ ∀ᶠ n in atTop, g n < n := by
  have band : ∀ᶠ n : ℕ in atTop, (n:ℝ)/8 < g n ∧ g n < n := by
    filter_upwards [quarter.eventually (Ioo_mem_nhds (show (1/8:ℝ)<1/4 by norm_num)
      (show (1/4:ℝ)<1 by norm_num)),eventually_ge_atTop 1] with n h hn
    have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
    have low := (lt_div_iff₀ hn').mp h.1
    have high := (div_lt_iff₀ hn').mp h.2
    exact ⟨by linarith,by exact_mod_cast (by linarith : (g n:ℝ)<n)⟩
  refine ⟨tendsto_atTop.2 (fun k => ?_),band.mono (fun _ h => h.2)⟩
  filter_upwards [band,eventually_ge_atTop (8*k)] with n h hn
  have hn' : 8*(k:ℝ)≤n := by exact_mod_cast hn
  exact_mod_cast (by linarith [h.1] : (k:ℝ)≤g n)

private theorem small_error {K a : ℝ} (hK : 0<K) (ha : 0<a) :
    ∀ᶠ n : ℕ in atTop, exp (-(K*(n:ℝ)^a)) ≤ ((n:ℝ)^2)⁻¹ := by
  have bound := (isLittleO_log_rpow_atTop ha).bound (show 0<K/2 by linarith)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually bound,eventually_ge_atTop 1] with n h hn
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have pos : 0 < (n:ℝ) := by linarith
  simp only [Real.norm_eq_abs,abs_of_nonneg (log_nonneg hn'),
    abs_of_nonneg (rpow_nonneg pos.le a)] at h
  calc
    _ ≤ exp (-(log n+log n)) := exp_le_exp.mpr (by linarith)
    _ = _ := by rw [exp_neg,exp_add,exp_log pos]; ring

/-- Lemma 6.2. The product along a strictly decreasing predecessor chain
is uniformly positive. On its tail, each factor is at least 1−1/n²,
whose finite products telescope. -/
theorem lemma6_2 {f : ℕ → ℝ} {a : ℝ} (ha : 0<a)
    (unit : ∀ n, 0≤f n ∧ f n≤1) (base : ∀ᶠ n in atTop, f n<1)
    (rec : QuarterRecurrence f a) : ∃ δ : ℝ, 0<δ ∧ ∀ᶠ n in atTop, f n<1-δ := by
  classical
  obtain ⟨K,hK,g,hg,step⟩ := rec
  obtain ⟨go,down⟩ := scale_bounds hg
  obtain ⟨B,hB⟩ := eventually_atTop.mp base
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    (((step.and down).and (go.eventually (eventually_ge_atTop (max B 2)))).and (small_error hK ha))
  let M := max (max B 2) N
  have BM : B≤M := le_trans (le_max_left ..) (le_max_left ..)
  obtain ⟨b,hb,hmin⟩ := (Icc B M).exists_min_image (fun j => 1-f j) (nonempty_Icc.mpr BM)
  let d := (1-f b)/2
  have hd : 0<d := by dsimp [d]; linarith [hB b (mem_Icc.mp hb).1]
  have invariant (n : ℕ) (start : B≤n) : d*(1+((n:ℝ))⁻¹) ≤ 1-f n := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases small : n≤M
      · have m := hmin n (mem_Icc.mpr ⟨start,small⟩)
        have inv : ((n:ℝ))⁻¹≤1 := by
          by_cases z : n=0
          · simp [z]
          · exact inv_le_one_of_one_le₀ (by exact_mod_cast (show 1≤n by omega))
        nlinarith [mul_le_mul_of_nonneg_left inv hd.le,show 2*d=1-f b by dsimp [d]; ring]
      · have nN : N≤n := (le_max_right _ _ : N≤M).trans (by omega)
        obtain ⟨⟨⟨hstep,less⟩,far⟩,err⟩ := hN n nN
        have big : 2≤g n := (le_max_right ..).trans far
        have prior := ih (g n) less ((le_max_left ..).trans far)
        have npos : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
        have gpos : 0<(g n:ℝ) := by exact_mod_cast (show 0<g n by omega)
        have nm : 1<(n:ℝ) := by exact_mod_cast (show 1<n by omega)
        have gprev : (g n:ℝ)≤(n:ℝ)-1 := by
          have : (g n:ℝ)+1≤n := by exact_mod_cast less
          linarith
        have inv := one_div_le_one_div_of_le gpos gprev
        have factor : 1+1/((n:ℝ)-1)≤1+((g n:ℝ))⁻¹ := by simpa [one_div] using inv
        have prv := (mul_le_mul_of_nonneg_left factor hd.le).trans prior
        have epos : 0 ≤ 1-((n:ℝ)^2)⁻¹ := by
          have := inv_le_one_of_one_le₀ (show 1≤(n:ℝ)^2 by nlinarith)
          linarith
        have telescope : d*(1+((n:ℝ))⁻¹) =
            (1-((n:ℝ)^2)⁻¹)*(d*(1+1/((n:ℝ)-1))) := by
          field_simp [npos.ne',show (n:ℝ)-1≠0 by linarith]
          ring
        rw [telescope]
        apply le_trans (mul_le_mul_of_nonneg_left prv epos)
        apply le_trans _ hstep
        have square : f (g n)^2≤f (g n) := by
          nlinarith [mul_nonneg (unit (g n)).1 (sub_nonneg.mpr (unit (g n)).2)]
        exact mul_le_mul (by linarith) (by linarith) (sub_nonneg.mpr (unit _).2) (by linarith)
  refine ⟨d/2,by linarith,?_⟩
  filter_upwards [eventually_ge_atTop B] with n hn
  have inv := invariant n hn
  have pos : 0≤((n:ℝ))⁻¹ := by positivity
  nlinarith [mul_nonneg hd.le pos]

private theorem error_tendsto {K a : ℝ} (hK : 0<K) (ha : 0<a) :
    Tendsto (fun n : ℕ => exp (-(K*(n:ℝ)^a))) atTop (𝓝 0) :=
  tendsto_exp_neg_atTop_nhds_zero.comp
    (((tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop).const_mul_atTop hK)

/-- Claim 6.4. Every positive limsup strictly below one contradicts
the squared failure probability in (6.2). -/
theorem claim6_4 {f : ℕ → ℝ} {a : ℝ} (ha : 0<a) (unit : ∀ n, 0≤f n ∧ f n≤1)
    (base : ∀ᶠ n in atTop, f n<1) (rec : QuarterRecurrence f a) :
    Tendsto f atTop (𝓝 0) := by
  obtain ⟨δ,hδ,gap⟩ := lemma6_2 ha unit base rec
  obtain ⟨K,hK,g,quarter,step⟩ := rec
  let L := limsup f atTop
  have upper : IsBoundedUnder (· ≤ ·) atTop f := isBoundedUnder_of ⟨1,fun n => (unit n).2⟩
  have lower := isCoboundedUnder_le_of_le atTop (fun n => (unit n).1)
  have lone : L<1 := lt_of_le_of_lt (limsup_le_of_le lower (gap.mono (fun _ h => h.le))) (by linarith)
  have nonpos : L≤0 := by
    by_contra! pos
    have lsmall : L^2 < L := by nlinarith [mul_pos pos (sub_pos.mpr lone)]
    have ltroot : L < sqrt L := by
      by_contra! h
      nlinarith [sq_sqrt pos.le,mul_nonneg (sub_nonneg.mpr h) (add_nonneg pos.le (sqrt_nonneg L))]
    obtain ⟨c,lc,cr⟩ := exists_between ltroot
    have small : c^2<L := by
      nlinarith [sq_sqrt pos.le,mul_pos (sub_pos.mpr cr) (add_pos_of_nonneg_of_pos (sqrt_nonneg L) (pos.trans lc))]
    have error := (error_tendsto hK ha).eventually (gt_mem_nhds (show 0 < (L-c^2)/2 by linarith))
    have tail := (scale_bounds quarter).1.eventually (eventually_lt_of_limsup_lt lc upper)
    have bound : ∀ᶠ n in atTop, f n ≤ c^2+(L-c^2)/2 := by
      filter_upwards [step,tail,error] with n hstep hprev he
      have sq : f (g n)^2≤c^2 := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hprev.le) (add_nonneg (unit (g n)).1 (pos.trans lc).le)]
      have hpos := mul_nonneg (exp_pos (-(K*(n:ℝ)^a))).le (sq_nonneg (f (g n)))
      change exp (-(K*(n:ℝ)^a)) < (L-c^2)/2 at he
      nlinarith
    have bad : L ≤ c^2+(L-c^2)/2 := limsup_le_of_le lower bound
    linarith
  apply tendsto_order.mpr
  constructor
  · intro x hx
    exact Eventually.of_forall (fun n => hx.trans_le (unit n).1)
  · intro x hx
    exact eventually_lt_of_limsup_lt (nonpos.trans_lt hx) upper

end
end EvenDegeneracy.Recurrence
