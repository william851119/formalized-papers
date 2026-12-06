import Spread.LocalLimits
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace Spread
open Filter
open scoped Topology
noncomputable section

def lineRoot (s m : ℕ) : ℝ := (m:ℝ)^(1/(s:ℝ))

theorem lineRoot_pow {s : ℕ} (hs : 0<s) (m : ℕ) : lineRoot s m ^ s = (m:ℝ) := by
  simpa [lineRoot,one_div] using Real.rpow_inv_natCast_pow (Nat.cast_nonneg m) hs.ne'

theorem one_le_lineRoot (s : ℕ) {m : ℕ} (hm : 0<m) : 1≤lineRoot s m :=
  Real.one_le_rpow (by exact_mod_cast hm) (by positivity)

private theorem moment_algebra {ι : Type*} [Fintype ι] {s γ L : ℕ} (hs : 0<s) (hγ : 0<γ)
    (m : ι → ℕ) (mass : ∑ i, m i=γ*L) (c : ℝ)
    (ineq : testVolume s (lineRoot s L) (γ*c) ≤ ∑ i, localVolume s γ (m i) (lineRoot s (m i)) c) :
    ∑ i, (m i:ℝ)*(lineRoot s (m i)-1) ≤ (L:ℝ)*(lineRoot s L-1) := by
  let D : ℝ := (s+1).factorial
  have ds : D=(s+1)*(s.factorial:ℝ) := by simp [D,Nat.factorial_succ]
  have dp : 0<D := by dsimp [D]; positivity
  have sp : (0:ℝ)<s := by exact_mod_cast hs
  have gp : (0:ℝ)<γ := by exact_mod_cast hγ
  have cmass : ∑ i, (m i:ℝ) = (γ:ℝ)*L := by exact_mod_cast mass
  have test : D*testVolume s (lineRoot s L) (γ*c) =
      ((s:ℝ)+1)*γ*c*L - s*L*lineRoot s L := by
    unfold testVolume
    rw [pow_succ,lineRoot_pow hs]
    change D*(_+_/D)=_
    field_simp
    rw [ds]
    ring
  have localEq (i : ι) : D*localVolume s γ (m i) (lineRoot s (m i)) c =
      ((s:ℝ)+1)*c*(m i) + (1-1/(γ:ℝ))*s*(m i) - s*((m i:ℝ)*lineRoot s (m i)) := by
    unfold localVolume highVolume
    rw [pow_succ,lineRoot_pow hs]
    change D*(_/D + _*(_+_/D))=_
    field_simp
    rw [ds]
    ring
  have ineq' := mul_le_mul_of_nonneg_left ineq dp.le
  rw [test,Finset.mul_sum] at ineq'
  simp_rw [localEq] at ineq'
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,
    ←Finset.mul_sum,cmass] at ineq'
  simp_rw [mul_sub,mul_one]
  rw [Finset.sum_sub_distrib,cmass]
  have cancel : (1-1/(γ:ℝ))*s*(γ*L) = s*(γ*L)-s*L := by field_simp
  rw [cancel] at ineq'
  nlinarith only [ineq',sp]

/-- Take the limit first in the jet order, then let the horizontal degree
approach its critical value from below. -/
theorem lemma_four_four_from_counts (F : Type*) [Field F] {ι : Type*} [Fintype ι]
    {s γ L : ℕ} (hs : 0<s) (hγ : 0<γ) (hL : 0<L) (m : ι → ℕ) (hm : ∀ i, 0<m i)
    (mass : ∑ i, m i=γ*L) (c : ℕ) (room : lineRoot s L ≤ (γ:ℝ)*c)
    (heights : ∀ i, lineRoot s (m i) ≤ c)
    (counts : ∀ ε : ℝ, 0<ε → ε<1 → ∀ᶠ n : ℕ in atTop,
      Module.finrank F (testSpace F s (threshold ((1-ε)*lineRoot s L) n)
        (threshold ((γ:ℝ)*c) n)) ≤ ∑ i, localCount s γ (m i) (lineRoot s (m i)) c n) :
    ∑ i, (m i:ℝ)*(lineRoot s (m i)-1) ≤ (L:ℝ)*(lineRoot s L-1) := by
  apply moment_algebra hs hγ m mass c
  have bound (ε : ℝ) (h₀ : 0<ε) (h₁ : ε<1) :
      testVolume s ((1-ε)*lineRoot s L) (γ*c) ≤ ∑ i, localVolume s γ (m i) (lineRoot s (m i)) c := by
    have lp := one_le_lineRoot s hL
    have u0 : 0<(1-ε)*lineRoot s L := mul_pos (by linarith) (by linarith)
    have uv : (1-ε)*lineRoot s L ≤ (γ:ℝ)*c := by nlinarith only [room,h₀,lp]
    have t := test_dimension_limit F s u0 uv
    have right := tendsto_finset_sum Finset.univ (fun i _ =>
      local_count_limit s γ (m i) hγ (one_le_lineRoot s (hm i)) (heights i))
    apply le_of_tendsto_of_tendsto t right
    filter_upwards [counts ε h₀ h₁] with n hn
    simp only [div_eq_mul_inv, ←Finset.sum_mul]
    simp only [←div_eq_mul_inv]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast hn
  have cont : Continuous (fun ε : ℝ => testVolume s ((1-ε)*lineRoot s L) ((γ:ℝ)*c)) := by
    unfold testVolume
    fun_prop
  have lim := cont.continuousAt (x:=0) |>.tendsto.mono_left (nhdsWithin_le_nhds (s:=Set.Ioi (0:ℝ)))
  have B := le_of_tendsto lim (b := ∑ i, localVolume s γ (m i) (lineRoot s (m i)) c) (by
    filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
      (gt_mem_nhds (zero_lt_one : (0:ℝ)<1))] with ε hp h1
    exact bound ε hp h1)
  simpa using B

end
end Spread
