import Oddtown.Inversion
import Oddtown.MatrixEstimate
import Oddtown.SharpUpper

namespace Oddtown
open Finset Matrix Module Submodule
open scoped Classical
noncomputable section
variable {I J K : Type*} [Fintype I] [Fintype J] [Fintype K] {p : ℕ} [Fact p.Prime]

/-- Lemma 3.5. The probability that all output coordinates are binary. -/
theorem lemma3_5 (L : Matrix I J (ZMod p)) (distinct : Function.Injective L.col)
    (odd : 3≤p) (lower : 36*log₂ p≤Fintype.card I)
    (upper : (Fintype.card I:ℝ)≤3*log₂ (Fintype.card J)) :
    ((binarySupports L).card:ℝ)/(2:ℝ)^Fintype.card I≤
      3*(2:ℝ)^(-(Fintype.card I:ℝ)/(36*(p:ℝ)^2)) := by
  apply probability_from_atoms L distinct odd lower upper
  intro T S good x
  simpa only [Fintype.card_coe] using binaryMass_le _ good x

/-- Lemma 3.3. A binary matrix with distinct rows and columns has
the improved residue-field row-rank bound in the stated range. -/
theorem lemma3_3 (M : Matrix K J (ZMod p)) (binary : ∀ k j, M k j=0 ∨ M k j=1)
    (rows : Function.Injective M) (cols : Function.Injective M.col) (odd : 3≤p)
    (lower : 36*log₂ p ≤ (finrank (ZMod p) (span (ZMod p) (Set.range M)):ℝ))
    (upper : (finrank (ZMod p) (span (ZMod p) (Set.range M)):ℝ) ≤ 3*log₂ (Fintype.card J)) :
    (1+1/(36*(p:ℝ)^2))*(log₂ (Fintype.card K)-2) ≤
      finrank (ZMod p) (span (ZMod p) (Set.range M)) := by
  classical
  obtain ⟨T,L,size,distinct,num⟩ := normalize_binary_rows M binary rows cols
  rw [←size] at lower upper ⊢
  have prob := lemma3_5 L distinct odd (by simpa using lower) (by simpa using upper)
  simpa using rank_from_normalization L num prob

/-- The same pivot reduction after selecting one representative from
each distinct column of an incidence matrix. -/
theorem componentRankEstimate : ComponentRankEstimate := by
  intro n p inst odd G lower upper
  classical
  obtain ⟨T,L,size,distinct,num⟩ := normalize_incidence (p:=p) G
  rw [←size] at lower upper ⊢
  have prob := lemma3_5 L distinct odd (by simpa using lower)
    (by simpa only [Fintype.card_coe,columnCount] using upper)
  simpa using rank_from_normalization L num prob

/-- Theorem 1.3. The correction to the logarithmic coefficient sums
the reciprocal squares of all odd prime factors except the smallest. -/
theorem theorem1_3 {ℓ : ℕ} (ell : 0<ℓ) (two : 2≤(oddDivisors ℓ).card) :
    ∃ N : ℕ, ∀ n≥N, (maxSize ℓ n:ℝ) ≤
      ℓ.primeFactors.card*(n:ℝ)-(2*ℓ.primeFactors.card+epsilon ℓ)*log₂ n :=
  theorem1_3_of_component_rank componentRankEstimate ell two

end
end Oddtown
