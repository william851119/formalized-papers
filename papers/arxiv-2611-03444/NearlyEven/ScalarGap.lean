import NearlyEven.ScalarRecurrence

namespace NearlyEven.Scalar
open Filter Real Finset EvenDegeneracy.Asymptotics
open scoped Topology
noncomputable section

private theorem shrink_step {f : ℕ→ℝ} {q : ℝ} (qp : 0<q) (ql : q<1) (rec : Recurrence f q)
    (unit : ∀n,0≤f n ∧ f n≤1) (B : ℕ) :
    ∀ᶠ n : ℕ in atTop,let m := n-shrink n
      B≤m ∧ m<n ∧ (1-((n:ℝ)^2)⁻¹)*(1-f m)≤1-f n := by
  obtain ⟨s₀,bounds⟩ := rec
  have hg := (power_grows (by norm_num : (0:ℝ)<4/5)).eventually_ge_atTop ((s₀:ℝ)+1)
  have a := powers (by norm_num : (3/4:ℝ)<4/5) (8/q)
  have b := powers (by norm_num : (4/5:ℝ)<1) 4
  have err := exp_dominates_polynomial (by norm_num : (0:ℝ)<4/5) (show 0<q/4 by positivity) 2
  filter_upwards [hg,a,b,err,eventually_ge_atTop (2*B+4)] with n big scale room err nB
  let s := shrink n
  let m := n-s
  dsimp only
  have lo : (n:ℝ)^(4/5:ℝ)≤s := Nat.le_ceil _
  have hi : (s:ℝ)<(n:ℝ)^(4/5:ℝ)+1 := Nat.ceil_lt_add_one (rpow_nonneg (Nat.cast_nonneg n) _)
  rw [rpow_one] at room
  have nn : (4:ℝ)≤n := by exact_mod_cast (show 4≤n by omega)
  have hs : 2*s≤n := by exact_mod_cast (by linarith : 2*(s:ℝ)≤n)
  have sp : 0<s := Nat.cast_pos.mp (lt_of_lt_of_le (by positivity : (0:ℝ)<(s₀:ℝ)+1) (big.trans lo))
  have sm : s≤m := by dsimp [m]; omega
  have mp : 0<m := sp.trans_le sm
  have s0 : s₀≤s := by exact_mod_cast (by linarith : (s₀:ℝ)≤s)
  have fit : (s:ℝ)≤(m:ℝ)^(4/3:ℝ) := (Nat.cast_le.mpr sm).trans
    (by simpa only [rpow_one] using rpow_le_rpow_of_exponent_le (show 1≤(m:ℝ) by exact_mod_cast mp) (by norm_num : (1:ℝ)≤4/3))
  have eq : s+1*m=n := by dsimp only [m]; omega
  have step := (bounds sp mp (by decide : 0<1) s0 fit).2
  rw [eq] at step
  have sc := mul_le_mul_of_nonneg_left scale qp.le
  have simplify : q*(8/q*(n:ℝ)^(3/4:ℝ))=8*(n:ℝ)^(3/4:ℝ) := by field_simp
  rw [simplify] at sc
  have e := (error_exp qp ql n s).trans (exp_le_exp.mpr (show 2*(n:ℝ)^(3/4:ℝ)-q*s/2≤-(q/4*(n:ℝ)^(4/5:ℝ)) by
    linarith [mul_le_mul_of_nonneg_left lo qp.le]))
  rw [exp_neg] at e
  have inv := one_div_le_one_div_of_le (by positivity : (0:ℝ)<(n:ℝ)^2) err
  simp only [one_div] at inv
  refine ⟨by change B≤m; dsimp only [m]; omega,by change m<n; dsimp only [m]; omega,?_⟩
  change _*(1-f m)≤_
  rw [mul_comm] at step
  exact (mul_le_mul_of_nonneg_right (sub_le_sub_left (e.trans inv) 1) (sub_nonneg.mpr (unit _).2)).trans step

/-- The telescope over decreasing predecessor arguments, started above the
finite range on which the success probability is known to be positive. -/
theorem proposition2_9 {f : ℕ→ℝ} {q : ℝ} (qp : 0<q) (ql : q<1)
    (unit : ∀n,0≤f n ∧ f n≤1) (rec : Recurrence f q) {n₀ : ℕ} (start : 16≤n₀) (base : ∀n≥n₀,f n<1) :
    ∃c₀ : ℝ,0<c₀ ∧ ∀n≥n₀,f n≤1-c₀ := by
  obtain ⟨N,step⟩ := eventually_atTop.mp (shrink_step qp ql rec unit n₀)
  let M := max N n₀
  obtain ⟨j,hj,least⟩ := (Icc n₀ M).exists_min_image (fun j=>1-f j) (nonempty_Icc.mpr (le_max_right ..))
  let d := (1-f j)/2
  have dp : 0<d := by dsimp [d]; linarith [base j (mem_Icc.mp hj).1]
  have inv (n : ℕ) (hn : n₀≤n) : d*(1+((n:ℝ))⁻¹)≤1-f n := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      have np : 1<(n:ℝ) := by exact_mod_cast (show 1<n by omega)
      by_cases low : n≤M
      · have b := least n (mem_Icc.mpr ⟨hn,low⟩)
        have inv := inv_le_one_of_one_le₀ np.le
        nlinarith [mul_le_mul_of_nonneg_left inv dp.le,show 2*d=1-f j by dsimp [d]; ring]
      · let m := n-shrink n
        obtain ⟨mB,mn,recStep⟩ := step n ((le_max_left N n₀).trans (le_of_not_ge low))
        change n₀≤m at mB
        change m<n at mn
        have prior := ih m mn mB
        have mp : 0<(m:ℝ) := by exact_mod_cast (show 0<m by omega)
        have smaller : (m:ℝ)≤(n:ℝ)-1 := by
          have e : (m:ℝ)+1≤n := by exact_mod_cast mn
          linarith
        have frac := one_div_le_one_div_of_le mp smaller
        have bound := (mul_le_mul_of_nonneg_left (add_le_add_right frac 1) dp.le).trans (by simpa only [one_div] using prior)
        have fac : 0≤1-((n:ℝ)^2)⁻¹ := sub_nonneg.mpr (inv_le_one_of_one_le₀ (by nlinarith))
        calc
          _ = (1-((n:ℝ)^2)⁻¹)*(d*(1+1/((n:ℝ)-1))) := by field_simp [show (n:ℝ)-1≠0 by linarith]; ring
          _ ≤ _ := (mul_le_mul_of_nonneg_left bound fac).trans recStep
  refine ⟨d,dp,fun n hn=>?_⟩
  have h := inv n hn
  nlinarith [mul_nonneg dp.le (inv_nonneg.mpr (Nat.cast_nonneg n : (0:ℝ)≤n))]

end
end NearlyEven.Scalar
