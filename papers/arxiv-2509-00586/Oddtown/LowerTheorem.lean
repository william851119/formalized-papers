import Oddtown.LowerDegree
import Oddtown.LowerProjective
import Oddtown.LowerMain
import Oddtown.UpperTheorem

namespace Oddtown
open Filter Topology
noncomputable section

/-- Proposition 2.6. All prescribed orders m≥2 are achieved after adjusting
the multiplicative constant, with the exponent 1+max eᵢₜφ(pₜ^αₜ). -/
theorem proposition2_6 {ℓ : ℕ} (pos : ℓ≠0) (composite : 2≤ℓ.primeFactors.card) :
    ∃ K : ℝ, 0<K ∧ ∀ (i : ℓ.primeFactors) (m : ℕ), 2≤m →
      RankBlock pos i m (K*blockCost ℓ.primeFactors.card (maxBlockDegree ℓ+1) m) := by
  obtain ⟨c,K,R₀,hc,hK,hR,scales⟩ := proposition2_5 pos composite
  exact prescribed_of_scales pos composite hc hK hR scales

/-- Theorem 1.1. The deficit from ωn is O_ℓ(n^((ω−2)/(ω−1)) (log₂ n)^C),
where C is the logarithmic exponent obtained in Section 2.3. -/
theorem theorem1_1 {ℓ : ℕ} (pos : 0<ℓ) (composite : 2≤ℓ.primeFactors.card) :
    ∃ K : ℝ, 0<K ∧ ∀ᶠ n : ℕ in atTop,
      (ℓ.primeFactors.card:ℝ)*n - K *
        (n:ℝ)^(((ℓ.primeFactors.card:ℝ)-2)/((ℓ.primeFactors.card:ℝ)-1)) *
        (log₂ n)^(maxBlockDegree ℓ+1) ≤ maxSize ℓ n := by
  obtain ⟨L,hL,blocks⟩ := proposition2_6 pos.ne' composite
  simpa only [blockCost,scaleExponent,mul_assoc] using lower_from_prescribed pos.ne' composite hL blocks

/-- The leading coefficient conclusion of Theorem 1.1. -/
theorem theorem1_1_limit {ℓ : ℕ} (pos : 0<ℓ) (composite : 2≤ℓ.primeFactors.card) :
    Tendsto (fun n : ℕ => (maxSize ℓ n:ℝ)/n) atTop (𝓝 (ℓ.primeFactors.card:ℝ)) := by
  obtain ⟨K,_,bound⟩ := theorem1_1 pos composite
  exact leading_from_lower (D:=maxBlockDegree ℓ+1) (C:=K) pos composite
    (by simpa only [blockCost,scaleExponent,mul_assoc] using bound)

/-- The negative answer to the question of Babai and Frankl. -/
theorem eventually_exceeds_ground {ℓ : ℕ} (pos : 0<ℓ) (composite : 2≤ℓ.primeFactors.card) :
    ∀ᶠ n : ℕ in atTop, n<maxSize ℓ n := by
  have h : (1:ℝ)<ℓ.primeFactors.card := by exact_mod_cast (show 1<ℓ.primeFactors.card by omega)
  filter_upwards [(theorem1_1_limit pos composite).eventually_const_lt h,eventually_gt_atTop (0:ℕ)] with n b hn
  have := (lt_div_iff₀ (by exact_mod_cast hn : (0:ℝ)<n)).mp b
  simpa using this

/-- The remark after Theorem 1.1 for two distinct prime factors. -/
theorem two_prime_factors_lower {ℓ : ℕ} (pos : 0<ℓ) (two : ℓ.primeFactors.card=2) :
    ∃ K : ℝ, 0<K ∧ ∀ᶠ n : ℕ in atTop,
      2*n-K*(log₂ n)^(maxBlockDegree ℓ+1) ≤ maxSize ℓ n := by
  simpa [two] using theorem1_1 pos two.ge

/-- The two-sided estimate in the final remark of Section 2 for modulus 6. -/
theorem modulus_six :
    ∃ K : ℝ, 0<K ∧ ∀ᶠ n : ℕ in atTop,
      2*n-K*(log₂ n)^3≤maxSize 6 n ∧ (maxSize 6 n:ℝ)≤2*n-4*log₂ n+11 := by
  have two : (6:ℕ).primeFactors.card=2 := by simp [primeFactors_six]
  obtain ⟨K,pos,lower⟩ := two_prime_factors_lower (by norm_num) two
  refine ⟨K,pos,?_⟩
  filter_upwards [lower,eventually_ge_atTop 4] with n lo hn
  exact ⟨by simpa [maxBlockDegree_six] using lo,by
    convert theorem1_2 (by norm_num : (0:ℕ)<6) two.ge hn using 1
    norm_num [two]⟩

end
end Oddtown
