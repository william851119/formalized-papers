import NearlyEven.ScalarRecurrence

namespace NearlyEven.Scalar
open Filter Real Finset EvenDegeneracy.Asymptotics
open scoped Topology
noncomputable section

private theorem log_drop {n m : ℕ} (hn : 16≤n) (hm : 16≤m) (small : (m:ℝ)≤(n:ℝ)^(4/5:ℝ)) :
    L m≤L n-1/8 := by
  have np : 1<(n:ℝ) := by exact_mod_cast (show 1<n by omega)
  have mp : 1<(m:ℝ) := by exact_mod_cast (show 1<m by omega)
  have npos : 0<(n:ℝ) := by linarith
  have hi := log_le_log (by linarith : 0<(m:ℝ)) small
  rw [log_rpow npos] at hi
  have h := log_le_log (log_pos mp) hi
  rw [log_mul (by norm_num : (4/5:ℝ)≠0) (log_pos np).ne'] at h
  have l := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4/5)
  unfold L; linarith

private theorem rounding (n m : ℕ) (start : 16≤n) (mp : 0<m) (short : (m:ℝ)≤R n/32) :
    ∃s b : ℕ, 0<b ∧ n=s+b*m ∧ R n/16≤s ∧ (s:ℝ)<R n/16+m := by
  let k := ⌈R n/16⌉₊
  let b := (n-k)/m
  let s := n-b*m
  have nn : 0≤(n:ℝ) := Nat.cast_nonneg _
  have ls := one_le_L start
  have r0 : 0≤R n := div_nonneg nn (zero_le_one.trans ls)
  have rN : R n≤n := (div_le_iff₀ (zero_lt_one.trans_le ls)).mpr (by nlinarith [mul_le_mul_of_nonneg_left ls nn])
  have lo : R n/16≤k := Nat.le_ceil _
  have hi : (k:ℝ)<R n/16+1 := Nat.ceil_lt_add_one (by positivity)
  have large : m+k≤n := by
    have nn' : (16:ℝ)≤n := by exact_mod_cast start
    exact_mod_cast (by linarith : (m:ℝ)+k≤n)
  have bn : 0<b := Nat.div_pos (by omega) mp
  have rem := Nat.mod_lt (n-k) mp
  have eq := Nat.div_add_mod (n-k) m
  change m*b+(n-k)%m=n-k at eq
  rw [Nat.mul_comm m b] at eq
  have id : s=k+(n-k)%m := by dsimp [s]; omega
  refine ⟨s,b,bn,by dsimp [s]; omega,?_,?_⟩
  · exact lo.trans (Nat.cast_le.mpr (by omega))
  · have floor : ((n-k)%m:ℝ)+1≤m := by exact_mod_cast rem
    rw [id,Nat.cast_add]; linarith

private theorem block_properties (s₀ B : ℕ) {q : ℝ} (qp : 0<q) (ql : q<1) :
    ∀ᶠ n : ℕ in atTop,∃s m b : ℕ,0<s ∧ B≤m ∧ 16≤m ∧ m<n ∧ 0<b ∧ n=s+b*m ∧
      s₀≤s ∧ (s:ℝ)≤(m:ℝ)^(4/3:ℝ) ∧ R n+R m≤(b:ℝ)*R m ∧ error q n s≤exp (-(2*(q/128)*R n)) := by
  have grow := (power_grows (by norm_num : (0:ℝ)<3/4)).eventually_ge_atTop (max (B:ℝ) 16)
  filter_upwards [eventually_ge_atTop 16,grow,powers (by norm_num : (3/4:ℝ)<4/5) 2,
    rate_beats_power (by norm_num : (3/4:ℝ)<1) (by norm_num : (0:ℝ)<64),
    rate_beats_power (by norm_num : (3/4:ℝ)<1) (show 0<128/q by positivity),
    R_grows.eventually_ge_atTop (16*((s₀:ℝ)+1))] with n hn far gap low loss tail
  let m := block n
  let x := (n:ℝ)^(3/4:ℝ)
  have one : 1≤(n:ℝ) := by exact_mod_cast (show 1≤n by omega)
  have xp : 1≤x := one_le_rpow one (by norm_num)
  have floor : x≤m := Nat.le_ceil _
  have ceil : (m:ℝ)<x+1 := Nat.ceil_lt_add_one (zero_le_one.trans xp)
  have m0 : B≤m := by exact_mod_cast ((le_max_left ..).trans (far.trans floor))
  have m16 : 16≤m := by exact_mod_cast ((le_max_right ..).trans (far.trans floor))
  have mp : 0<m := by omega
  have sx : (m:ℝ)≤2*x := by linarith
  have small : (m:ℝ)≤R n/32 := by change 64*x≤_ at low; linarith
  obtain ⟨s,b,bp,total,slo,shi⟩ := rounding n m hn mp small
  have s0 : s₀+1≤s := by exact_mod_cast (show (s₀:ℝ)+1≤s by linarith)
  have npow : (n:ℝ)≤(m:ℝ)^(4/3:ℝ) := by
    have raise := rpow_le_rpow (zero_le_one.trans xp) floor (by norm_num : (0:ℝ)≤4/3)
    change ((n:ℝ)^(3/4:ℝ))^(4/3:ℝ)≤_ at raise
    rw [←rpow_mul (Nat.cast_nonneg n)] at raise
    norm_num at raise
    exact raise
  have sn : s≤n := by omega
  have mN : m<n := by have := Nat.mul_le_mul_right m bp; omega
  have logs := log_drop hn m16 (sx.trans gap)
  have cut : (R n)*(L n)=(n:ℝ) := div_mul_cancel₀ _ (ne_of_gt (zero_lt_one.trans_le (one_le_L hn)))
  have size : (n:ℝ)=(s:ℝ)+(b:ℝ)*m := by exact_mod_cast total
  have rn : 0≤R n := div_nonneg (Nat.cast_nonneg _) (zero_le_one.trans (one_le_L hn))
  have plan : R n+R m≤(b:ℝ)*R m := by
    have lp := zero_lt_one.trans_le (one_le_L m16)
    have upper := mul_le_mul_of_nonneg_left logs rn
    change R n+(m:ℝ)/L m≤(b:ℝ)*((m:ℝ)/L m)
    field_simp
    linarith [show (s:ℝ)+m≤R n/8 by linarith]
  have err := error_exp qp ql n s
  have scaled := mul_le_mul_of_nonneg_left loss qp.le
  change q*(128/q*x)≤q*R n at scaled
  rw [show q*(128/q*x)=128*x by field_simp] at scaled
  change error q n s≤exp (2*x-q*s/2) at err
  refine ⟨s,m,b,by omega,m0,m16,mN,bp,total,by omega,(Nat.cast_le.mpr sn).trans npow,plan,err.trans (exp_le_exp.mpr ?_)⟩
  linarith only [scaled,mul_le_mul_of_nonneg_left slo qp.le]

theorem scalar_reduction {f : ℕ→ℝ} {q : ℝ} (qp : 0<q) (ql : q<1) (rec : Recurrence f q) (B : ℕ) :
    ∃a : ℝ,0<a ∧ ∀ᶠ n : ℕ in atTop,∃m b : ℕ,B≤m ∧ 16≤m ∧ m<n ∧
      R n+R m≤(b:ℝ)*R m ∧ f n≤(f m)^b+exp (-(2*a*R n)) := by
  obtain ⟨s₀,step⟩ := rec
  refine ⟨q/128,by positivity,?_⟩
  filter_upwards [block_properties s₀ B qp ql] with n h
  obtain ⟨s,m,b,sp,bm,mp,mn,bp,id,s0,fit,rate,err⟩ := h
  have bound := (step sp (by omega : 0<m) bp s0 fit).1
  rw [←id] at bound
  exact ⟨m,b,bm,mp,mn,rate,bound.trans (add_le_add_right err _)⟩

end
end NearlyEven.Scalar
