import EvenDegeneracy.Recurrence
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

namespace EvenDegeneracy.Recurrence
open Filter Real
open scoped Topology
noncomputable section

private theorem scale_gain {a : ℝ} (ha : 0<a) (half : a<1/2) {g : ℕ → ℕ}
    (quarter : Tendsto (fun n : ℕ => (g n:ℝ)/n) atTop (𝓝 (1/4))) :
    ∃ s : ℝ, 1<s ∧ ∀ᶠ n : ℕ in atTop, s*(n:ℝ)^a ≤ 2*(g n:ℝ)^a := by
  have atHalf : (1/4:ℝ)^(1/2:ℝ)=1/2 := by
    rw [←sqrt_eq_rpow,sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]
    norm_num
  have gain := rpow_lt_rpow_of_exponent_gt (show (0:ℝ)<1/4 by norm_num)
    (show (1/4:ℝ)<1 by norm_num) half
  rw [atHalf] at gain
  obtain ⟨s,hs,hs'⟩ := exists_between (show 1 < 2*(1/4:ℝ)^a by linarith)
  have lim : Tendsto (fun n : ℕ => 2*((g n:ℝ)/n)^a) atTop (𝓝 (2*(1/4:ℝ)^a)) :=
    tendsto_const_nhds.mul (((continuous_rpow_const ha.le).tendsto _).comp quarter)
  refine ⟨s,hs,?_⟩
  filter_upwards [lim.eventually (lt_mem_nhds hs'),eventually_ge_atTop 1] with n large hn
  have hn' : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  change s < 2*((g n:ℝ)/n)^a at large
  rw [div_rpow (Nat.cast_nonneg _) hn'.le,←mul_div_assoc] at large
  exact ((lt_div_iff₀ (rpow_pos_of_pos hn' a)).mp large).le

private theorem choose_cutoff {s : ℝ} (hs : 1<s) :
    ∃ A : ℝ, 0<A ∧ exp (-A)+exp (-((s-1)*A))≤1 := by
  let A := max (log 2) (log 2/(s-1))
  have p : 0<s-1 := by linarith
  have left : log 2≤A := le_max_left ..
  have right : log 2≤(s-1)*A := by
    have := (div_le_iff₀ p).mp (le_max_right (log 2) (log 2/(s-1)))
    linarith
  have half : exp (-log 2)=(1/2:ℝ) := by rw [exp_neg,exp_log (by norm_num)]; norm_num
  exact ⟨A,(log_pos (by norm_num : (1:ℝ)<2)).trans_le left,by
    linarith [exp_le_exp.mpr (neg_le_neg left),exp_le_exp.mpr (neg_le_neg right)]⟩

/-- Theorem 6.3, in terms of the failure recurrence (5.5). The gain
in the squared probability is strict whenever the exponent is below 1/2. -/
theorem exponential_of_recurrence {f : ℕ → ℝ} {a : ℝ} (ha : 0<a) (half : a<1/2)
    (unit : ∀ n, 0≤f n ∧ f n≤1) (base : ∀ᶠ n in atTop, f n<1)
    (rec : QuarterRecurrence f a) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ n : ℕ in atTop, f n≤exp (-(C*(n:ℝ)^a)) := by
  have small := claim6_4 ha unit base rec
  obtain ⟨K,hK,g,quarter,step⟩ := rec
  obtain ⟨s,hs,gain⟩ := scale_gain ha half quarter
  obtain ⟨A,hA,cut⟩ := choose_cutoff hs
  obtain ⟨B,baseB⟩ := eventually_atTop.mp (small.eventually (gt_mem_nhds (exp_pos (-A))))
  obtain ⟨go,less⟩ := scale_bounds quarter
  have grows : Tendsto (fun n : ℕ => K*(n:ℝ)^a) atTop atTop :=
    ((tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop).const_mul_atTop hK
  obtain ⟨M,hM⟩ := eventually_atTop.mp
    (((((step.and gain).and less).and (go.eventually (eventually_ge_atTop B))).and
      (grows.eventually (eventually_ge_atTop (2*A)))).and (eventually_ge_atTop 1))
  obtain ⟨⟨_,kM⟩,mpos⟩ := hM M le_rfl
  have mreal : 0<(M:ℝ) := by exact_mod_cast (show 0<M by omega)
  have mp := rpow_pos_of_pos mreal a
  let C := A/(M:ℝ)^a
  have hC : 0<C := div_pos hA mp
  have atM : C*(M:ℝ)^a=A := div_mul_cancel₀ _ mp.ne'
  have twoC : 2*C≤K := by
    apply le_of_mul_le_mul_right (a:=(M:ℝ)^a) _ mp
    change 2*(A/(M:ℝ)^a)*(M:ℝ)^a≤K*(M:ℝ)^a
    rwa [mul_assoc,div_mul_cancel₀ _ mp.ne']
  have ind (n : ℕ) (bn : B≤n) : f n≤exp (-(C*(n:ℝ)^a)) := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      have mono : Monotone (fun j : ℕ => C*(j:ℝ)^a) := fun i j hij =>
        mul_le_mul_of_nonneg_left (rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hij) ha.le) hC.le
      by_cases low : n≤M
      · apply (baseB n bn).le.trans
        apply exp_le_exp.mpr
        linarith [show C*(n:ℝ)^a≤C*(M:ℝ)^a from mono low]
      · obtain ⟨⟨⟨⟨⟨hstep,hgain⟩,down⟩,far⟩,_⟩,_⟩ := hM n (by omega)
        let x := (n:ℝ)^a
        let y := (g n:ℝ)^a
        have hx : 0≤x := rpow_nonneg (Nat.cast_nonneg _) _
        have scale : A ≤ C*x := by rw [←atM]; exact mono (by omega)
        have prv := ih (g n) down far
        have sq : f (g n)^2≤exp (-(2*C*y)) := by
          rw [show -(2*C*y)=-(C*y)+(-(C*y)) by ring,exp_add]
          simpa [sq] using mul_self_le_mul_self (unit (g n)).1 prv
        have hgain' := mul_le_mul_of_nonneg_left hgain hC.le
        have split₁ : exp (-(K*x)) ≤ exp (-(C*x))*exp (-A) := by
          rw [←exp_add]
          apply exp_le_exp.mpr
          nlinarith [mul_nonneg (sub_nonneg.mpr twoC) hx]
        have split₂ : exp (-(2*C*y)) ≤ exp (-(C*x))*exp (-((s-1)*A)) := by
          rw [←exp_add]
          apply exp_le_exp.mpr
          change C*(s*x)≤C*(2*y) at hgain'
          nlinarith [mul_nonneg (sub_nonneg.mpr hs.le) (sub_nonneg.mpr scale)]
        have err := mul_nonneg (exp_pos (-(K*x))).le (sq_nonneg (f (g n)))
        change (1-exp (-(K*x)))*(1-f (g n)^2)≤1-f n at hstep
        change f n≤exp (-(C*x))
        apply le_trans (b:=exp (-(C*x))*(exp (-A)+exp (-((s-1)*A))))
        · nlinarith
        · simpa using mul_le_mul_of_nonneg_left cut (exp_pos (-(C*x))).le
  exact ⟨C,hC,(eventually_ge_atTop B).mono ind⟩

end
end EvenDegeneracy.Recurrence
