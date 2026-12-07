import CliquePowers.SmallPower
import CliquePowers.OrderedHyper
import CliquePowers.Parameter

namespace CliquePowers
open Finset

private theorem parameter_power {j r : ℕ} {p u C : ℝ} (hjr : j<r) (hp : 0<p)
    (hu : (r:ℝ)-1<u) (budget : C=(realChoose u j)^(1/p)*realChoose (u-j) (r-j)) :
    (j.factorial:ℝ)*((r-j).factorial:ℝ)^p*C^p = block 0 j u * (block j (r-j) u)^p := by
  have cast : ((r-j:ℕ):ℝ)=(r:ℝ)-j := Nat.cast_sub hjr.le
  have jr : (j:ℝ)<r := by exact_mod_cast hjr
  have a := realChoose_positive (by linarith : (j:ℝ)-1<u)
  have b := realChoose_positive (by rw [cast]; linarith : ((r-j:ℕ):ℝ)-1<u-j)
  have clear (s k : ℕ) : block s k u=(k.factorial:ℝ)*realChoose (u-s) k := by
    rw [block_shift,realChoose]
    field_simp
  rw [clear 0 j,clear j (r-j),Nat.cast_zero,sub_zero,budget,
    Real.mul_rpow (Real.rpow_nonneg a.le _) b.le,←Real.rpow_mul a.le,
    show 1/p*p=1 by field_simp,Real.rpow_one,Real.mul_rpow (by positivity) b.le]
  ring

/-- Theorem 10(i), using the increasing branch for the budget interpolation. -/
theorem theorem10i {V : Type*} [Fintype V] [DecidableEq V] (H : Finset (Finset V))
    {j r t : ℕ} {p C u : ℝ} (_hH : Uniform H r) (hj : 0<j) (hjr : j<r) (hrt : r<t)
    (hp : 0<p) (pt : p≤((t-j:ℕ):ℝ)/((r-j:ℕ):ℝ)) (_hC : 0<C)
    (bound : hyperNorm H j p≤C) (hu : (r:ℝ)-1<u)
    (budget : C=(realChoose u j)^(1/p)*realChoose (u-j) (r-j)) :
    ((hyperCliques H r t).card:ℝ)≤max (realChoose u t) 0 := by
  classical
  by_cases nonempty : (hyperCliques H r t).Nonempty
  · let ne := Ordered.inhabited nonempty (Ordered.hyper_uniform H r t)
    have hpw : 0≤hyperPower H j p := sum_nonneg fun _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _
    have normBound := Real.rpow_le_rpow (Real.rpow_nonneg hpw (1/p)) bound hp.le
    have powerBound : hyperPower H j p≤C^p := by
      simpa [hyperNorm,← Real.rpow_mul hpw,hp.ne'] using normBound
    have force := (Ordered.hyper_entropy_power H hjr.le hrt.le ne p hp).trans
      (mul_le_mul_of_nonneg_left powerBound (show 0≤(j.factorial:ℝ)*((r-j).factorial:ℝ)^p by positivity))
    rw [parameter_power hjr hp hu budget] at force
    have addR : j+(r-j)=r := by omega
    have addT : j+(r-j)+(t-r)=t := by omega
    have expo := (le_div_iff₀ (show 0<((r-j:ℕ):ℝ) by exact_mod_cast Nat.sub_pos_of_lt hjr)).mp pt
    have raw := entropy_clique_bound (Ordered.profile ne) (j:=j) (m:=r-j) (n:=t-r)
      (K:=(hyperCliques H r t).card) (p:=p) (u:=u) hj (Nat.sub_pos_of_lt hjr) hp (by rwa [addR])
      (by rw [Nat.cast_sub (by omega : r≤t)]; rw [Nat.cast_sub (by omega : j≤t)] at expo
          rw [Nat.cast_sub hjr.le] at expo ⊢; linarith)
      (fun i _ => Ordered.profile_one_le ne i)
      (by simpa only [addT] using Ordered.profile_step ne)
      (by simpa only [addT] using Ordered.profile_product ne (Ordered.hyper_uniform H r t)) force
    simpa only [addT] using raw
  · simp [not_nonempty_iff_eq_empty.mp nonempty]

end CliquePowers
