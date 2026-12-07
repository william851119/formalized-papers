import Oddtown.SharpDefinitions
import Oddtown.UpperTheorem

namespace Oddtown
open Finset
open scoped Classical
noncomputable section

private theorem log_half_complement {n k : ℕ} (positive : 0<n) (large : (n:ℝ)/2 < k) :
    log₂ n-1≤log₂ k := by
  have np : (0:ℝ)<n := by exact_mod_cast positive
  have h := Real.logb_le_logb_of_le (b:=2) (by norm_num) (half_pos np) large.le
  simpa only [log₂,Real.logb_div np.ne' (by norm_num : (2:ℝ)≠0),
    Real.logb_self_eq_one (by norm_num : (1:ℝ)<2)] using h

theorem basic_component_estimate {n ℓ p : ℕ} {F : Finset (Finset (Fin n))}
    (positive : 0<n) (odd : IsOddtown ℓ F) (hp : p∈ℓ.primeFactors)
    (large : (n:ℝ)/2 < (inactive F ℓ p).card) :
    ((active F ℓ p).card:ℝ) ≤ n-2*log₂ n+2 := by
  have pos : 0<(inactive F ℓ p).card := by
    have h : (0:ℝ)<n := by exact_mod_cast positive
    exact_mod_cast (half_pos h).trans large
  have h := component_log_bound odd hp pos
  rw [Fintype.card_fin] at h
  linarith [log_half_complement positive large]

/-- Equation (15) and its consequence for one good prime. A small rank
is impossible by the binary cube bound. A large rank already supplies
the required coefficient because the column count is at least n^(2/5). -/
theorem good_component_estimate (input : ComponentRankEstimate) {n ℓ p : ℕ}
    {F : Finset (Finset (Fin n))} (positive : 0<n) (ell : 0<ℓ)
    (threshold : 36*log₂ ℓ+2 ≤ log₂ n) (odd : IsOddtown ℓ F)
    (member : p∈oddDivisors ℓ) (good : p∉badPrimes F ℓ)
    (large : (n:ℝ)/2 < (inactive F ℓ p).card) :
    ((active F ℓ p).card:ℝ) ≤ n-(2+primeWeight p/18)*log₂ n+8 := by
  have hp := (mem_erase.mp member).2
  have ne := (mem_erase.mp member).1
  have prime := Nat.prime_of_mem_primeFactors hp
  letI : Fact p.Prime := ⟨prime⟩
  let G := inactive F ℓ p
  let d := componentDim p G
  let δ := 1/(36*(p:ℝ)^2)
  have hp3 : 3≤p := by have := prime.two_le; omega
  have pr : (3:ℝ)≤p := by exact_mod_cast hp3
  have np : (0:ℝ)<n := by exact_mod_cast positive
  have gp : (0:ℝ)<G.card := (half_pos np).trans large
  have cube : G.card≤2^d := cube_bound (ZMod p) G
  have cubeR : (G.card:ℝ)≤(2:ℝ)^d := by exact_mod_cast cube
  have logCube : log₂ G.card ≤ d := by
    simpa only [log₂,Real.logb_pow,Real.logb_self_eq_one (by norm_num : (1:ℝ)<2),mul_one] using
      Real.logb_le_logb_of_le (b:=2) (by norm_num) gp cubeR
  have logLarge : log₂ n-1≤log₂ G.card := log_half_complement positive large
  have pℓ : (p:ℝ)≤ℓ := by exact_mod_cast Nat.le_of_dvd ell (Nat.dvd_of_mem_primeFactors hp)
  have lp : log₂ p≤log₂ ℓ := Real.logb_le_logb_of_le (by norm_num) (by linarith) pℓ
  have lo : 36*log₂ p≤(d:ℝ) := by linarith
  have ln : 0≤log₂ n := Real.logb_nonneg (by norm_num) (by exact_mod_cast positive)
  have δp : 0≤δ := by dsimp [δ]; positivity
  have δs : δ≤1/5 := by
    change 1/(36*(p:ℝ)^2)≤_
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith [sq_nonneg ((p:ℝ)-3)]
  have rank : (1+δ)*log₂ n-4≤d := by
    by_cases hi : (d:ℝ)≤3*log₂ (columnCount G)
    · have used := input hp3 G lo hi
      change (1+δ)*(log₂ G.card-2) ≤ d at used
      nlinarith only [used,δs,mul_le_mul_of_nonneg_left logLarge (show 0≤1+δ by linarith)]
    · have many : (n:ℝ)^(2/5:ℝ)≤columnCount G :=
        le_of_not_gt (fun short => good (mem_filter.mpr ⟨hp,ne,short⟩))
      have logs := Real.logb_le_logb_of_le (b:=2) (by norm_num) (Real.rpow_pos_of_pos np _) many
      rw [Real.logb_rpow_eq_mul_logb_of_pos np] at logs
      change 2/5*log₂ n≤log₂ (columnCount G) at logs
      nlinarith only [lt_of_not_ge hi,logs,mul_le_mul_of_nonneg_right δs ln]
  have cap := component_rank_bound odd hp
  change (active F ℓ p).card+2*d≤Fintype.card (Fin n) at cap
  rw [Fintype.card_fin] at cap
  have realCap : ((active F ℓ p).card:ℝ)+2*(d:ℝ)≤n := by exact_mod_cast cap
  have identity : primeWeight p/18=2*δ := by dsimp [primeWeight,δ]; ring
  rw [identity]
  linarith

end
end Oddtown
