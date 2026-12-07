import ConvexHoles.PentagonRecurrence
import ConvexHoles.CountGrowth
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Log

namespace ConvexHoles
open Filter
open scoped Topology
noncomputable section

private theorem root_scale {t : ℕ} (large : 8+8^5≤t) :
    ∃ r : ℕ,8≤r ∧ r+r^5≤t ∧ t+1≤(4*r)^5 := by
  let p (v : ℕ) := v+v^5≤t
  let r := Nat.findGreatest p t
  have big : 8≤r := Nat.le_findGreatest (by omega : 8≤t) large
  have ok : p r := Nat.findGreatest_spec (by omega : 8≤t) large
  have next : ¬p (r+1) := by
    intro fit
    have : r+1≤r := Nat.le_findGreatest (show r+1≤t by dsimp [p] at fit; omega) fit
    omega
  change ¬r+1+(r+1)^5≤t at next
  have one : r+1≤(r+1)^5 := Nat.le_self_pow (by decide) _
  refine ⟨r,big,ok,?_⟩
  calc t+1 ≤ 2*(r+1)^5 := by omega
       _ ≤ 2*(2*r)^5 := by gcongr; omega
       _ ≤ (4*r)^5 := by ring_nf; omega

private theorem leastHoleCount_mono {d : ℕ} (hd : 0<d) (l : ℕ) : Monotone (leastHoleCount d l) := by
  intro n m nm
  obtain ⟨V,sz,gp,attain⟩ := leastHoleCount_attained hd l m
  exact attain ▸ leastHoleCount_le_of_le l gp (sz ▸ nm)

/-- Aichholzer et al.'s logarithmic exponent, derived from the explicit
divided-pentagon theorem. The minimum is taken over the actual planar point
sets and the logarithm in this statement is natural. -/
theorem pentagon_bound_of_divided (structural : DividedPentagon) :
    ∃ c : ℝ,0<c ∧ ∀ᶠ n : ℕ in atTop,c*(n:ℝ)*(Real.log (n:ℝ))^(4/5:ℝ)≤leastHoleCount 2 5 n := by
  let C : ℕ := 8+8^5
  refine ⟨1/15728640,by norm_num,?_⟩
  filter_upwards [eventually_ge_atTop (2^C)] with n hn
  have hnpos : 0<n := lt_of_lt_of_le (pow_pos (by decide : 0<2) C) hn
  let t := Nat.log 2 n
  have tc : C≤t := (Nat.le_log_iff_pow_le (by decide) hnpos.ne').mpr hn
  obtain ⟨r,big,fit,cover⟩ := root_scale tc
  have gain := pentagon_scale_gain (pentagon_recurrence structural) big t
  rw [min_eq_right (by omega : r^5≤t-r)] at gain
  have low : 2^t*r^4≤30720*leastHoleCount 2 5 (2^t) := by
    apply Nat.le_of_mul_le_mul_right (c:=r) _ (by omega)
    simpa only [pow_succ r 4,mul_assoc,mul_left_comm,mul_comm] using gain
  have hmono := leastHoleCount_mono (d:=2) (by decide) 5 (Nat.pow_log_le_self 2 hnpos.ne')
  have cnt : (2:ℝ)^t*(r:ℝ)^4≤30720*(leastHoleCount 2 5 n:ℝ) := by
    exact_mod_cast (low.trans (Nat.mul_le_mul_left 30720 hmono))
  have nMax : n≤2^(t+1) := (Nat.lt_pow_succ_log_self (by decide : 1<2) n).le
  have realMax : (n:ℝ)≤(2:ℝ)^(t+1) := by exact_mod_cast nMax
  have logn := Real.log_nonneg (show (1:ℝ)≤(n:ℝ) by exact_mod_cast hnpos)
  have ls : Real.log (n:ℝ)≤(t+1:ℕ) := by
    calc Real.log (n:ℝ) ≤ Real.log ((2:ℝ)^(t+1)) := Real.log_le_log (by positivity) realMax
         _ = ((t+1:ℕ):ℝ)*Real.log 2 := Real.log_pow _ _
         _ ≤ _ := by
           have hlog : Real.log 2≤1 := by
             convert Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2) using 1; norm_num
           simpa using mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg (t+1) : (0:ℝ)≤(t+1:ℕ))
  have coverR : ((t+1:ℕ):ℝ)≤(4*(r:ℝ))^5 := by exact_mod_cast cover
  have p : (Real.log (n:ℝ))^(4/5:ℝ)≤(4*(r:ℝ))^4 := by
    calc (Real.log (n:ℝ))^(4/5:ℝ) ≤ ((4*(r:ℝ))^5)^(4/5:ℝ) :=
           Real.rpow_le_rpow logn (ls.trans coverR) (by norm_num)
         _ = _ := by
           rw [←Real.rpow_natCast (4*(r:ℝ)) 5,←Real.rpow_mul (by positivity)]
           norm_num
  have prod : (n:ℝ)*(Real.log (n:ℝ))^(4/5:ℝ) ≤ (2:ℝ)^(t+1)*(4*(r:ℝ))^4 :=
    mul_le_mul realMax p (Real.rpow_nonneg logn _) (by positivity)
  rw [pow_succ] at prod
  nlinarith only [prod,cnt]

theorem pentagon_source_lower (structural : DividedPentagon) : HoleCountLower 2 5 1 (4/5) := by
  simpa [HoleCountLower] using pentagon_bound_of_divided structural

theorem pentagon_superlinear (structural : DividedPentagon) :
    Tendsto (fun n : ℕ => (leastHoleCount 2 5 n:ℝ)/n) atTop atTop := by
  obtain ⟨c,hc,lower⟩ := pentagon_bound_of_divided structural
  have grow : Tendsto (fun n : ℕ => (Real.log (n:ℝ))^(4/5:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<4/5)).comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  apply tendsto_atTop.mpr
  intro M
  filter_upwards [lower,grow.eventually_ge_atTop (M/c),eventually_ge_atTop (1:ℕ)] with n ln high hn
  have scale := (div_le_iff₀ hc).mp high
  apply (le_div_iff₀ (by exact_mod_cast hn : (0:ℝ)<n)).mpr
  calc M*(n:ℝ) ≤ ((Real.log (n:ℝ))^(4/5:ℝ)*c)*n := mul_le_mul_of_nonneg_right scale (Nat.cast_nonneg _)
       _ = c*(n:ℝ)*(Real.log (n:ℝ))^(4/5:ℝ) := by ring
       _ ≤ _ := ln

end
end ConvexHoles
