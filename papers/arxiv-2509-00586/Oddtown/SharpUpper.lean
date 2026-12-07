import Oddtown.SharpAsymptotic
import Oddtown.SharpSum

namespace Oddtown
open Finset Filter
open scoped Classical
noncomputable section

/-- Theorem 1.3 from the incidence-matrix form of Lemma 3.3. All prime
components and exceptional cases use the original Oddtown family. -/
theorem theorem1_3_of_component_rank (input : ComponentRankEstimate) {ℓ : ℕ}
    (ell : 0<ℓ) (two : 2≤(oddDivisors ℓ).card) :
    ∃ N : ℕ, ∀ n≥N, (maxSize ℓ n:ℝ) ≤ ℓ.primeFactors.card*(n:ℝ) -
      (2*ℓ.primeFactors.card+epsilon ℓ)*log₂ n := by
  let w : ℝ := ℓ.primeFactors.card
  let e := epsilon ℓ
  let K := 2*w+e
  have ep : 0<e := epsilon_pos two
  have wp : 2≤w := by
    have sub : oddDivisors ℓ⊆ℓ.primeFactors := erase_subset ..
    dsimp [w]
    exact_mod_cast two.trans (card_le_card sub)
  have kp : 0<K := by dsimp [K]; linarith
  have logs : Tendsto (fun n : ℕ => log₂ n) atTop atTop :=
    (Real.tendsto_logb_atTop (b:=2) (by norm_num)).comp tendsto_natCast_atTop_atTop
  apply eventually_atTop.mp
  filter_upwards [eventually_ge_atTop 1,logs.eventually_ge_atTop (36*log₂ ℓ+2),
    logs.eventually_ge_atTop (72*w/e),
    log_cost_below_power (2*K) (2*w*ℓ) (show (0:ℝ)<1/5 by norm_num)] with n hn threshold absorb poly
  have nr : (1:ℝ)≤n := by exact_mod_cast hn
  have ln : 0≤log₂ n := Real.logb_nonneg (by norm_num) nr
  have power : (n:ℝ)^(1/5:ℝ)≤n := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le nr (by norm_num : (1/5:ℝ)≤1)
  have wℓ : 0≤w*(ℓ:ℝ) := mul_nonneg (by linarith) (Nat.cast_nonneg _)
  have cost : 0≤K*log₂ n := mul_nonneg kp.le ln
  obtain ⟨F,odd,attains⟩ := exists_maxSize ℓ n
  rw [←attains]
  change (F.card:ℝ)≤w*n-K*log₂ n
  by_cases large : ∀ p∈ℓ.primeFactors, (n:ℝ)/2<(inactive F ℓ p).card
  · rcases lemma3_4 hn ell odd with few|saved
    · have comp := good_component_sum input hn ell threshold F odd large
      have weights := good_prime_weight F two few
      let t := ∑ p∈oddDivisors ℓ \ badPrimes F ℓ, primeWeight p
      change 20*e≤t at weights
      change (F.card:ℝ)≤w*n-(2*w+t/18)*log₂ n+8*w at comp
      have reserve := (div_le_iff₀ ep).mp absorb
      dsimp only [K]
      nlinarith only [comp,mul_le_mul_of_nonneg_right weights ln,reserve]
    · change (F.card:ℝ)≤w*n-(n:ℝ)^(1/5:ℝ)+w*ℓ at saved
      linarith
  · push Not at large
    obtain ⟨p,hp,small⟩ := large
    have bound : (active F ℓ p).card≤n := by simpa using component_bound odd hp
    have sum := active_add_inactive F ℓ p
    have h : (F.card:ℝ)≤(n:ℝ)+(inactive F ℓ p).card := by
      exact_mod_cast (show F.card≤n+(inactive F ℓ p).card by omega)
    nlinarith only [h,small,poly,power,wℓ,mul_le_mul_of_nonneg_right wp (by positivity : 0≤(n:ℝ))]

end
end Oddtown
