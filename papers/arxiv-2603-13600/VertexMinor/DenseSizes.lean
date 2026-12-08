import VertexMinor.FairTheorem
import Mathlib.Analysis.SpecialFunctions.Log.Base

namespace VertexMinor
open Real Filter EvenDegeneracy.Random Fair
open scoped Classical
noncomputable section

/-- The sizes, fair failure and union-bound estimates for the retained block in Theorem 1.3. -/
structure DenseSizes (n k s : ℕ) (q : ℝ) : Prop where
  small : k≤s
  room : s≤n
  mixing : (s:ℝ)≤q^2*(n-s:ℕ)/6
  fair : prob (graphLaw (Fin s) (1/2) (by norm_num) (by norm_num))
    (fun G=>¬Universal G k) ≤ (2:ℝ)^(-q^2*n/40)
  total : (n.choose k:ℝ)*((2:ℝ)^(-q^2*n/40)+(2:ℝ)^(-q^2*(n-s:ℕ)/6))
    ≤ (2:ℝ)^(-q^2*n/100)

theorem eventually_dense_sizes : ∀ᶠ n : ℕ in atTop, ∀q : ℝ, 0≤q → q≤1 →
    100*log n/sqrt n≤q → ∀ k : ℕ, (k:ℝ)≤q*sqrt n/100 →
    DenseSizes n k ⌊q^2*n/12⌋₊ q := by
  obtain ⟨s₀,uniform⟩ := eventually_atTop.mp uniform_fairError
  have grows : Tendsto (fun n : ℕ=>log (n:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 1,grows.eventually_ge_atTop ((s₀:ℝ)+1)] with n hn large
  intro q hq qle thresh k hsmall
  let a := q*sqrt n
  let z := q^2*n
  let s := ⌊z/12⌋₊
  have np : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have na : 0≤a := mul_nonneg hq (sqrt_nonneg _)
  have az : a^2=z := by dsimp [a,z]; rw [mul_pow,Real.sq_sqrt np.le]
  have lo : 100*log n≤a := (div_le_iff₀ (sqrt_pos.mpr np)).mp thresh
  have ss : (s:ℝ)≤z/12 := Nat.floor_le (by dsimp [z]; positivity)
  have lt : z/12 < (s:ℝ)+1 := Nat.lt_floor_add_one _
  have big : 100≤a := by linarith [show 0≤(s₀:ℝ) by positivity]
  have bigZ : 200≤z := by nlinarith [sq_nonneg (a-100)]
  have zle : z≤n := by
    unfold z
    exact mul_le_of_le_one_left np.le (by nlinarith [mul_nonneg hq (sub_nonneg.mpr qle)])
  have fits : s≤n := by exact_mod_cast (show (s:ℝ)≤n by linarith)
  have rlarge : (n:ℝ)/2≤(n-s:ℕ) := by rw [Nat.cast_sub fits]; linarith
  have mix : z/12≤q^2*(n-s:ℕ)/6 := by
    dsimp only [z]
    nlinarith [mul_le_mul_of_nonneg_left rlarge (sq_nonneg q)]
  have ksq : (k:ℝ)^2≤s/500 := by
    change (k:ℝ)≤a/100 at hsmall
    have A : (k:ℝ)^2≤(a/100)^2 := sq_le_sq' (by linarith [show 0≤(k:ℝ) by positivity]) hsmall
    nlinarith
  have sk : k≤s := by
    have h : (k:ℝ)≤s := by
      by_cases one : k=0
      · simp [one]
      · have k1 : (1:ℝ)≤k := by exact_mod_cast (show 1≤k by omega)
        nlinarith [mul_nonneg (sub_nonneg.mpr k1) (Nat.cast_nonneg k)]
    exact_mod_cast h
  have starts : s₀≤s := by
    apply Nat.le_floor
    change (s₀:ℝ) ≤ z/12
    nlinarith [sq_nonneg (a-10)]
  have f := (fair_failure k s).trans (uniform s starts k ksq)
  have expo : -(s:ℝ)*0.32≤ -z/40 := by linarith
  have fb := f.trans (rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2) expo)
  refine ⟨sk,fits,ss.trans mix,by simpa only [z,neg_mul] using fb,?_⟩
  have base : 1/2≤log 2 := by
    have L := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<(2:ℝ)⁻¹)
    rw [log_inv] at L
    norm_num at L
    linarith
  have logb_le : logb 2 n≤2*log n := by
    rw [logb,div_le_iff₀ (by linarith)]
    nlinarith [mul_nonneg (Real.log_nonneg (show (1:ℝ)≤n by exact_mod_cast hn)) (show 0≤log 2-1/2 by linarith)]
  have cnt : (n.choose k:ℝ)≤(2:ℝ)^(z/100) := by
    apply le_trans (show (n.choose k:ℝ)≤(n:ℝ)^k by exact_mod_cast Nat.choose_le_pow n k)
    calc (n:ℝ)^k = ((2:ℝ)^(logb 2 n))^k := by rw [rpow_logb (by norm_num) (by norm_num) np]
         _ = (2:ℝ)^(logb 2 n*k) := by rw [rpow_mul_natCast (by norm_num : (0:ℝ)≤2)]
         _ ≤ _ := by
           apply rpow_le_rpow_of_exponent_le (by norm_num)
           have lk : logb 2 n ≤ a/50 := by linarith
           have kn : (k:ℝ)≤a/100 := hsmall
           have prod := mul_le_mul lk kn (Nat.cast_nonneg k) (by positivity : 0≤a/50)
           nlinarith
  have delta : -q^2*(n-s:ℕ)/6 ≤ -z/40 := by linarith
  have one : (2:ℝ)^(-q^2*(n-s:ℕ)/6) ≤ (2:ℝ)^(-z/40) :=
    rpow_le_rpow_of_exponent_le (by norm_num) delta
  simp only [neg_mul]
  change (n.choose k:ℝ)*((2:ℝ)^(-z/40)+_)≤(2:ℝ)^(-z/100)
  calc _ ≤ (2:ℝ)^(z/100)*((2:ℝ)^(-z/40)+2^(-z/40)) := mul_le_mul cnt (add_le_add le_rfl (by simpa only [neg_mul] using one)) (by positivity) (by positivity)
       _ = (2:ℝ)^(z/100+1-z/40) := by
         rw [show z/100+1-z/40=z/100+(1+-z/40) by ring,rpow_add (by norm_num : (0:ℝ)<2),
           rpow_add (by norm_num : (0:ℝ)<2),rpow_one]
         ring
       _ ≤ _ := rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)

end
end VertexMinor
