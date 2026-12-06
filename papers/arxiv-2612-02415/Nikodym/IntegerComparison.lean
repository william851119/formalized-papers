import Nikodym.PaleyCertificate
import Nikodym.RankedIntegers

/-! The unconditional integer comparison in §3.1. The finite ranked block supplies
the integer set used in the paper's no-wraparound construction. -/

namespace Nikodym

/-- Every sufficiently long interval contains a square-difference-free set of
cardinality at least its length to the power three quarters. -/
theorem integer_square_difference_free_sets :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∃ I : Set ℤ, SquareDifferenceFree I ∧
      (∀ x ∈ I, 1 ≤ x ∧ x ≤ (N:ℤ)) ∧ (N:ℝ)^(3/(4:ℝ)) ≤ I.ncard := by
  obtain ⟨q,H,c,⟨A⟩,base,gap⟩ := SquareFreeConstruction.certified_block
  exact SquareFreeConstruction.large_integer_sets_of_block A base gap

/-- The integer no-wraparound construction itself realizes the historical
five-quarter matching bound over all sufficiently large prime fields. -/
theorem integer_matching_five_quarters :
    ∃ Q : ℕ, ∀ (q : ℕ) [Fact q.Prime], Q ≤ q →
    (q:ℝ)^(5/(4:ℝ))/(40*(20:ℝ)^(3/(4:ℝ))) ≤ (IM (ZMod q) 2:ℝ) := by
  obtain ⟨N₀,large⟩ := integer_square_difference_free_sets
  refine ⟨max 400 (10*N₀),?_⟩
  intro q _ hq
  have q400 := (le_max_left 400 (10*N₀)).trans hq
  have threshold : (10:ℝ)*N₀ ≤ (q:ℝ) := by exact_mod_cast (le_max_right 400 (10*N₀)).trans hq
  have n0 : N₀ ≤ ⌊(q:ℝ)/10⌋₊ := Nat.le_floor (by linarith)
  obtain ⟨I,free,interval,count⟩ := large _ n0
  apply intPaley_five_quarters I free _ q400 count
  intro x hx
  obtain ⟨pos,bound⟩ := interval x hx
  exact ⟨pos,(by exact_mod_cast bound : (x:ℝ) ≤ (⌊(q:ℝ)/10⌋₊:ℝ)).trans (Nat.floor_le (by positivity))⟩

end Nikodym
