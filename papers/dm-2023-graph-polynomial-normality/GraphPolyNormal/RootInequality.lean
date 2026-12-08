import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

namespace GraphPolyNormal
open Finset Real Filter Asymptotics
open scoped Topology
noncomputable section
variable {ι : Type*} [DecidableEq ι]

/-- The roots exceeding the reciprocal square root of the row length. -/
private def active (S : Finset ι) (x : ι→ℝ) :=
  S.filter (fun i=>(sqrt (S.card:ℝ))⁻¹≤x i)

private theorem active_count (S : Finset ι) (x : ι→ℝ) (pos : ∀i∈S,0<x i) (big : 4≤S.card)
    (prod : ((S.card:ℝ))⁻¹≤∏i∈S,x i) (budget : ∑i∈S,x i≤(S.card:ℝ)^2) :
    (S.card:ℝ) ≤ 10*((active S x).card:ℝ) := by
  let A := active S x
  let s := (S.card:ℝ)
  let k := (A.card:ℝ)
  have sub : A⊆S := filter_subset ..
  have four : 4≤s := by dsimp [s]; exact_mod_cast big
  have sp : 0<s := by linarith
  have lp : 0<log s := log_pos (by linarith)
  have above := log_le_log (inv_pos.mpr sp) prod
  rw [log_inv,log_prod (fun i hi=>(pos i hi).ne')] at above
  have up (i) (h : i∈S) : log (x i)≤2*log s := (log_le_log (pos i h) ((single_le_sum
    (fun j hj=>(pos j hj).le) h).trans budget)).trans_eq (by simp [s,log_pow])
  have down (i) (h : i∈S\A) : log (x i) ≤ -(log s)/2 := by
    have out := (mem_sdiff.mp h).2
    have cut : x i < (sqrt s)⁻¹ := lt_of_not_ge (fun hi=>out (mem_filter.mpr ⟨(mem_sdiff.mp h).1,hi⟩))
    have l := log_le_log (pos i (mem_sdiff.mp h).1) cut.le
    rwa [log_inv,log_sqrt sp.le,neg_div] at *
  have a := sum_le_sum (fun i (hi:i∈A)=>up i (sub hi))
  have b := sum_le_sum (fun i (hi:i∈S\A)=>down i hi)
  have n := card_le_card sub
  simp only [sum_const,nsmul_eq_mul,card_sdiff_of_subset sub,Nat.cast_sub n] at a b
  rw [←sum_sdiff sub] at above
  change -log s≤_ at above
  have lin : (s-2)*log s≤5*k*log s := by
    change _≤k*(2*log s) at a
    change _≤(s-k)*(-(log s)/2) at b
    linarith only [a,b,above]
  have z := (mul_le_mul_iff_left₀ lp).mp lin
  change s≤10*k
  linarith

omit [DecidableEq ι] in
private theorem reciprocal_bound (S : Finset ι) (x : ι→ℝ) (pos : ∀i∈S,0<x i) (big : 4≤S.card) :
    ((active S x).card:ℝ)^2 ≤ (∑i∈S,x i/(1+x i)^2)*
      (∑i∈S,x i+(S.card:ℝ)*(2+sqrt (S.card:ℝ))) := by
  let A := active S x
  let s := (S.card:ℝ)
  let f i := x i/(1+x i)^2
  let g i := x i+2+(x i)⁻¹
  have sub : A⊆S := filter_subset ..
  have sp : 0<s := by dsimp [s]; exact_mod_cast (show 0<S.card by omega)
  have fp (i) (hi : i∈S) : 0≤f i := div_nonneg (pos i hi).le (sq_nonneg _)
  have gp (i) (hi : i∈S) : 0≤g i := by dsimp [g]; positivity [pos i hi]
  have cs := sum_sq_le_sum_mul_sum_of_sq_le_mul A (fun i hi=>fp i (sub hi)) (fun i hi=>gp i (sub hi))
    (r:=fun _=>1) (fun i hi=>by
      have xi := pos i (sub hi)
      dsimp [f,g]
      apply le_of_eq
      field_simp
      ring)
  have sumF := sum_le_sum_of_subset_of_nonneg (f:=f) sub (fun i hi _=>fp i hi)
  have sumG : ∑i∈A,g i ≤ ∑i∈S,x i+s*(2+sqrt s) := by
    have t (i) (h : i∈A) : (x i)⁻¹≤sqrt s := by
      have low := (mem_filter.mp h).2
      change (sqrt s)⁻¹≤x i at low
      exact (inv_le_comm₀ (pos i (sub h)) (sqrt_pos.mpr sp)).mpr low
    calc
      _ ≤ ∑i∈A,(x i+(2+sqrt s)) := sum_le_sum (fun i h=>by dsimp [g]; linarith [t i h])
      _ ≤ ∑i∈S,(x i+(2+sqrt s)) := sum_le_sum_of_subset_of_nonneg sub
        (fun i hi _=>by positivity [pos i hi])
      _ = _ := by simp [s,sum_add_distrib,mul_add]
  simpa only [sum_const,nsmul_eq_mul,mul_one] using cs.trans (mul_le_mul sumF sumG
    (sum_nonneg (fun i hi=>gp i (sub hi))) (sum_nonneg fp))

/-- Lemma 2.1. A positive product bounded away from zero and a root sum
of smaller order than the square of the row length force variance growth. -/
theorem lemma2_1 {ι : ℕ→Type*} [∀n,DecidableEq (ι n)] (S : (n:ℕ)→Finset (ι n))
    (x : (n:ℕ)→ι n→ℝ) (pos : ∀n,∀i∈S n,0<x n i)
    (lengths : Tendsto (fun n=>(S n).card) atTop atTop)
    (product : ∃c : ℝ,0<c ∧ ∀ᶠ n in atTop,c≤∏i∈S n,x n i)
    (small : (fun n=>∑i∈S n,x n i) =o[atTop] (fun n=>((S n).card:ℝ)^2)) :
    Tendsto (fun n=>∑i∈S n,x n i/(1+x n i)^2) atTop atTop := by
  obtain ⟨c,cp,bound⟩ := product
  have grow := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp lengths
  apply tendsto_atTop.mpr
  intro M
  let K := max M 1
  let δ := 1/(400*K)
  have kp : 0<K := zero_lt_one.trans_le (le_max_right ..)
  have dp : 0<δ := by dsimp [δ]; positivity
  have ro := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/2)).comp grow
  filter_upwards [bound,lengths.eventually_ge_atTop 4,grow.eventually_ge_atTop c⁻¹,
    small.bound dp,ro.eventually_ge_atTop (4/δ)] with n product big sc tiny root
  let s := ((S n).card:ℝ)
  let X := ∑i∈S n,x n i
  let F := ∑i∈S n,x n i/(1+x n i)^2
  let k := ((active (S n) (x n)).card:ℝ)
  have sp : 0<s := by dsimp [s]; exact_mod_cast (show 0<(S n).card by omega)
  have xp : 0≤X := sum_nonneg (fun i hi=>(pos n i hi).le)
  have fp : 0≤F := sum_nonneg (fun i hi=>div_nonneg (pos n i hi).le (sq_nonneg _))
  have ko : 1≤K := le_max_right ..
  have do' : δ≤1 := (div_le_one (by positivity : 0<400*K)).mpr (by linarith)
  change ‖X‖≤δ*‖s^2‖ at tiny
  rw [norm_eq_abs,abs_of_nonneg xp,norm_eq_abs,abs_of_nonneg (sq_nonneg _)] at tiny
  have budget := tiny.trans ((mul_le_mul_of_nonneg_right do' (sq_nonneg s)).trans_eq (one_mul _))
  have num : s≤10*k := active_count _ _ (pos n) big ((inv_le_comm₀ sp cp).mpr sc |>.trans product) budget
  have cs : k^2≤F*(X+s*(2+sqrt s)) := reciprocal_bound _ _ (pos n) big
  change 4/δ≤s^(1/2:ℝ) at root
  rw [←sqrt_eq_rpow] at root
  have dr := (div_le_iff₀ dp).mp root
  have rp : 0≤sqrt s := sqrt_nonneg _
  have sr : 2≤sqrt s := le_sqrt_of_sq_le (by norm_num; dsimp [s]; exact_mod_cast big)
  have dS : 2+sqrt s≤δ*s := by
    have m := mul_le_mul_of_nonneg_right dr rp
    nlinarith only [m,congrArg (δ*·) (sq_sqrt sp.le),sr]
  have cost : X+s*(2+sqrt s)≤2*δ*s^2 := by
    nlinarith only [tiny,mul_le_mul_of_nonneg_left dS sp.le]
  have suff : K≤F := by
    by_contra! h
    have h1 := mul_lt_mul_of_pos_right h (show 0<2*δ*s^2 by positivity)
    have h2 := cs.trans (mul_le_mul_of_nonneg_left cost fp)
    have sq := pow_le_pow_left₀ sp.le num 2
    have eq : K*(2*δ*s^2)=s^2/200 := by dsimp [δ]; field_simp; ring
    rw [eq] at h1
    nlinarith only [h1,h2,sq,sq_pos_of_pos sp]
  exact (le_max_left ..).trans suff

end
end GraphPolyNormal
