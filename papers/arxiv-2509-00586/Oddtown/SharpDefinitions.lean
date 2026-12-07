import Oddtown.BadPrimes

namespace Oddtown
open Finset Module Submodule
open scoped Classical
noncomputable section

/-- Rank of the incidence matrix over the residue field at p. -/
def componentDim {n : ℕ} (p : ℕ) [Fact p.Prime] (G : Finset (Finset (Fin n))) :=
  finrank (ZMod p) (span (ZMod p) (Set.range (fun A : G => indicator (ZMod p) A.val)))

/-- The in-range rank estimate on incidence matrices resulting from
Lemma 3.3 after repeated columns have been deleted. -/
def ComponentRankEstimate : Prop :=
  ∀ {n p : ℕ} [Fact p.Prime], 3≤p → ∀ G : Finset (Finset (Fin n)),
    36*log₂ p ≤ (componentDim p G:ℝ) →
    (componentDim p G:ℝ) ≤ 3*log₂ (columnCount G) →
    (1+1/(36*(p:ℝ)^2))*(log₂ G.card-2) ≤ componentDim p G

def oddDivisors (ℓ : ℕ) := ℓ.primeFactors.erase 2

/-- P*_odd(ℓ) omits the smallest odd prime divisor. -/
def otherOddDivisors (ℓ : ℕ) : Finset ℕ :=
  if h : (oddDivisors ℓ).Nonempty then (oddDivisors ℓ).erase ((oddDivisors ℓ).min' h) else ∅

def primeWeight (p : ℕ) : ℝ := 1/(p:ℝ)^2

def epsilon (ℓ : ℕ) : ℝ := (∑ p∈otherOddDivisors ℓ, primeWeight p)/20

theorem epsilon_pos {ℓ : ℕ} (two : 2≤(oddDivisors ℓ).card) : 0<epsilon ℓ := by
  have ne := card_pos.mp (by omega : 0<(oddDivisors ℓ).card)
  have minmem := (oddDivisors ℓ).min'_mem ne
  have remainder : (otherOddDivisors ℓ).Nonempty := by
    apply card_pos.mp
    rw [otherOddDivisors,dif_pos ne,card_erase_of_mem minmem]
    omega
  refine div_pos (sum_pos (fun p hp => ?_) remainder) (by norm_num)
  have h := hp
  rw [otherOddDivisors,dif_pos ne] at h
  have factor := (mem_erase.mp (show p∈oddDivisors ℓ from (mem_erase.mp h).2)).2
  have pos : 0<(p:ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors factor).pos
  dsimp [primeWeight]
  positivity

end
end Oddtown
