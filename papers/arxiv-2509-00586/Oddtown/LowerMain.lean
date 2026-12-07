import Oddtown.LowerAsymptotic
import Oddtown.LowerGluing
import Oddtown.UpperComponents

namespace Oddtown
open Finset Filter Topology
open scoped Classical
noncomputable section

/-- The final choice of m in Section 2.4. Subtracting the rounded correction
budget leaves enough room to superimpose all prescribed-order blocks. -/
theorem lower_from_prescribed {ℓ D : ℕ} (pos : ℓ≠0) (hω : 2≤ℓ.primeFactors.card)
    {K : ℝ} (hK : 0<K) (blocks : ∀ (i : ℓ.primeFactors) (m : ℕ), 2≤m →
      RankBlock pos i m (K*blockCost ℓ.primeFactors.card D m)) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ n : ℕ in atTop,
      (ℓ.primeFactors.card:ℝ)*n-C*blockCost ℓ.primeFactors.card D n ≤ maxSize ℓ n := by
  letI : NeZero ℓ := ⟨pos⟩
  letI : Nontrivial (ZMod ℓ) := ZMod.nontrivial_iff.mpr (by rintro rfl; simp at hω)
  let ω := ℓ.primeFactors.card
  let B : ℝ := correctionFactor ℓ * K
  have bpos : 0≤B := mul_nonneg (by positivity) hK.le
  have ell : (0:ℝ)<ω := by exact_mod_cast (show 0<ω by dsimp [ω]; omega)
  refine ⟨ω*(B+1),by positivity,?_⟩
  have sm : Tendsto (fun n : ℕ => B*(blockCost ω D n / n)) atTop (𝓝 0) := by
    simpa using (blockCost_div_tendsto hω D).const_mul B
  filter_upwards [sm.eventually_lt_const (by norm_num : (0:ℝ)<1/2),eventually_ge_atTop 6] with n tiny hn
  have nr : (6:ℝ)≤n := by exact_mod_cast hn
  have np : 0<(n:ℝ) := by linarith
  let w := blockCost ω D n
  have hw : 1≤w := one_le_blockCost hω (by linarith)
  have small : B*w < (n:ℝ)/2 := by
    change B*(w/n)<1/2 at tiny
    rw [←mul_div_assoc] at tiny
    linarith [(div_lt_iff₀ np).mp tiny]
  let lost := ⌈B*w⌉₊
  have lossLo : B*w≤lost := Nat.le_ceil _
  have lossHi : (lost:ℝ)<B*w+1 := Nat.ceil_lt_add_one (mul_nonneg bpos (by linarith))
  have room : lost+2≤n := by exact_mod_cast (show (lost:ℝ)+2≤n by linarith)
  let m := n-lost
  have m2 : 2≤m := by dsimp [m]; omega
  have mle : m≤n := Nat.sub_le _ _
  have mr : (m:ℝ)=(n:ℝ)-lost := Nat.cast_sub (by omega)
  have wm := blockCost_mono (D:=D) hω (x:=m) (y:=n)
    (by exact_mod_cast (show 1≤m by omega)) (by exact_mod_cast mle)
  choose M good rank using fun i => blocks i m m2
  have fit : (m:ℝ)+(correctionFactor ℓ:ℝ)*(K*blockCost ω D m)≤n := by
    rw [←mul_assoc]; change (m:ℝ)+B*blockCost ω D m≤n
    linarith [mul_le_mul_of_nonneg_left wm bpos]
  have hr : 0≤K*blockCost ω D m := mul_nonneg hK.le (le_trans (by norm_num : (0:ℝ)≤1)
    (one_le_blockCost hω (by exact_mod_cast m2)))
  have family := superimpose pos M good hr rank fit
  have rows : (ω:ℝ)*m≤maxSize ℓ n := by exact_mod_cast family
  change (ω:ℝ)*n-(ω*(B+1))*w≤maxSize ℓ n
  apply le_trans _ rows
  rw [mr]
  nlinarith [mul_le_mul_of_nonneg_left (show (lost:ℝ)≤(B+1)*w by nlinarith) ell.le]

theorem leading_from_lower {ℓ D : ℕ} (pos : 0<ℓ) (hω : 2≤ℓ.primeFactors.card)
    {C : ℝ} (lower : ∀ᶠ n : ℕ in atTop,
      (ℓ.primeFactors.card:ℝ)*n-C*blockCost ℓ.primeFactors.card D n ≤ maxSize ℓ n) :
    Tendsto (fun n : ℕ => (maxSize ℓ n:ℝ)/n) atTop (𝓝 (ℓ.primeFactors.card:ℝ)) := by
  let ω := ℓ.primeFactors.card
  have sm : Tendsto (fun n : ℕ => (ω:ℝ)-C*(blockCost ω D n/n)) atTop (𝓝 (ω:ℝ)) := by
    simpa using (tendsto_const_nhds (x:=(ω:ℝ))).sub ((blockCost_div_tendsto hω D).const_mul C)
  apply sm.squeeze' tendsto_const_nhds
  · filter_upwards [lower,eventually_gt_atTop (0:ℕ)] with n h hn
    apply (le_div_iff₀ (by exact_mod_cast hn : (0:ℝ)<n)).mpr
    have ne : (n:ℝ)≠0 := by positivity
    change ((ω:ℝ)-C*(blockCost ω D n/n))*n≤_
    rwa [sub_mul,mul_assoc,div_mul_cancel₀ _ ne]
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    obtain ⟨F,good,eq⟩ := exists_maxSize ℓ n
    apply (div_le_iff₀ (by exact_mod_cast hn : (0:ℝ)<n)).mpr
    rw [←eq]
    exact_mod_cast (show F.card≤ω*n by simpa [ω] using trivial_bound pos good)

end
end Oddtown
