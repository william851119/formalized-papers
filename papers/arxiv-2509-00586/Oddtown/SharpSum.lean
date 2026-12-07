import Oddtown.SharpComponent
import Oddtown.SharpPrimes

namespace Oddtown
open Finset
open scoped Classical
noncomputable section

/-- Sum the improved component bound over good odd primes and the
ordinary logarithmic bound over the remaining components. -/
theorem good_component_sum (input : ComponentRankEstimate) {n ℓ : ℕ}
    (positive : 0<n) (ell : 0<ℓ) (threshold : 36*log₂ ℓ+2≤log₂ n)
    (F : Finset (Finset (Fin n))) (odd : IsOddtown ℓ F)
    (large : ∀ p∈ℓ.primeFactors, (n:ℝ)/2<(inactive F ℓ p).card) :
    (F.card:ℝ) ≤ ℓ.primeFactors.card*(n:ℝ) -
      (2*ℓ.primeFactors.card+(∑ p∈oddDivisors ℓ \ badPrimes F ℓ, primeWeight p)/18)*log₂ n +
      8*ℓ.primeFactors.card := by
  let P := ℓ.primeFactors
  let T := oddDivisors ℓ \ badPrimes F ℓ
  have sub : T⊆P := fun _ h => (mem_erase.mp (mem_sdiff.mp h).1).2
  have point (p) (hp : p∈P) : ((active F ℓ p).card:ℝ) ≤
      (n:ℝ)-2*log₂ n+8-(if p∈T then primeWeight p*(log₂ n/18) else 0) := by
    by_cases good : p∈T
    · rw [if_pos good]
      have h := good_component_estimate input positive ell threshold odd (mem_sdiff.mp good).1
        (mem_sdiff.mp good).2 (large p hp)
      linarith
    · rw [if_neg good]
      linarith [basic_component_estimate positive odd hp (large p hp)]
  have sum := sum_le_sum point
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,←sum_filter,
    show P.filter (·∈T)=T by ext p; simp only [mem_filter]; exact and_iff_right_of_imp (fun hp => sub hp),←sum_mul] at sum
  have cover := (Nat.cast_le (α:=ℝ)).mpr (cover_bound ell odd)
  rw [Nat.cast_sum] at cover
  change (F.card:ℝ) ≤ (P.card:ℝ)*n-(2*P.card+(∑ p∈T,primeWeight p)/18)*log₂ n+8*P.card
  change (F.card:ℝ) ≤ ∑ p∈P, ((active F ℓ p).card:ℝ) at cover
  linarith

end
end Oddtown
