import Oddtown.SharpDefinitions

namespace Oddtown
open Finset
open scoped Classical
noncomputable section

/-- With at most one bad odd prime, the omitted reciprocal-square
weight is at most the weight of the smallest odd divisor. -/
theorem good_prime_weight {n ℓ : ℕ} (F : Finset (Finset (Fin n)))
    (two : 2≤(oddDivisors ℓ).card) (few : (badPrimes F ℓ).card≤1) :
    20*epsilon ℓ ≤ ∑ p∈oddDivisors ℓ \ badPrimes F ℓ, primeWeight p := by
  let P := oddDivisors ℓ
  have ne : P.Nonempty := card_pos.mp (by change 2≤P.card at two; omega)
  let m := P.min' ne
  have mm : m∈P := P.min'_mem ne
  have shape : otherOddDivisors ℓ=P.erase m := dif_pos ne
  have start : 20*epsilon ℓ = ∑ p∈P.erase m, primeWeight p := by
    dsimp only [epsilon]
    rw [shape]
    ring
  rw [start]
  by_cases no : badPrimes F ℓ=∅
  · rw [no,sdiff_empty]
    exact sum_le_sum_of_subset_of_nonneg (erase_subset ..) (fun p _ _ => by dsimp [primeWeight]; positivity)
  · obtain ⟨b,one⟩ := card_eq_one.mp (show (badPrimes F ℓ).card=1 by
      have := card_pos.mpr (nonempty_iff_ne_empty.mpr no)
      omega)
    have bad : b∈badPrimes F ℓ := one ▸ mem_singleton_self b
    have bp : b∈P := mem_erase.mpr ⟨(mem_filter.mp bad).2.1,(mem_filter.mp bad).1⟩
    have ord : m≤b := P.min'_le b bp
    have pos : 0<(m:ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors (mem_erase.mp mm).2).pos
    have mono : (m:ℝ)≤b := by exact_mod_cast ord
    have w : primeWeight b≤primeWeight m := by
      apply one_div_le_one_div_of_le (by positivity)
      exact pow_le_pow_left₀ pos.le mono 2
    have sm := sum_erase_add (f:=primeWeight) P mm
    have sb := sum_erase_add (f:=primeWeight) P bp
    rw [one,sdiff_singleton_eq_erase]
    linarith

end
end Oddtown
