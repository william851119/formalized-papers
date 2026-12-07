import Oddtown.ColumnBound
import Oddtown.UpperComponents

namespace Oddtown
open Finset
open scoped Classical
noncomputable section

/-- Odd prime divisors whose complementary incidence matrix has fewer
than n^(2/5) different columns. -/
def badPrimes {n : ℕ} (F : Finset (Finset (Fin n))) (ℓ : ℕ) : Finset ℕ :=
  ℓ.primeFactors.filter (fun p => p≠2 ∧ (columnCount (inactive F ℓ p):ℝ)<(n:ℝ)^(2/5:ℝ))

/-- Lemma 3.4. Two bad primes give a polynomial saving through repeated
columns unless their active families already overlap sufficiently. -/
theorem lemma3_4 {n ℓ : ℕ} (hn : 0<n) (pos : 0<ℓ) {F : Finset (Finset (Fin n))}
    (odd : IsOddtown ℓ F) :
    (badPrimes F ℓ).card≤1 ∨
      (F.card:ℝ) ≤ ℓ.primeFactors.card*(n:ℝ)-(n:ℝ)^(1/5:ℝ)+ℓ.primeFactors.card*ℓ := by
  classical
  by_cases few : (badPrimes F ℓ).card≤1
  · exact Or.inl few
  right
  obtain ⟨i,hi,j,hj,ne⟩ := one_lt_card.mp (Nat.lt_of_not_ge few)
  obtain ⟨ip,_,ib⟩ := mem_filter.mp hi
  obtain ⟨jp,_,jb⟩ := mem_filter.mp hj
  let O := active F ℓ i ∩ active F ℓ j
  let B := inactive F ℓ i ∪ inactive F ℓ j
  let w := ℓ.primeFactors.card
  have t : 2≤w := one_lt_card.mpr ⟨i,ip,j,jp,ne⟩
  have overlap : F.card+O.card ≤ w*n := by
    calc F.card+O.card = (ℓ.primeFactors.biUnion (active F ℓ)).card+O.card :=
           congrArg (fun E => E.card+O.card) (active_cover pos odd)
         _ ≤ _ := count_overlap ℓ.primeFactors _ ip jp ne (fun p hp => by simpa using component_bound odd hp)
  by_cases rich : (n:ℝ)^(1/5:ℝ) ≤ O.card
  · have total : (F.card:ℝ)+O.card≤(w:ℝ)*n := by exact_mod_cast overlap
    change (F.card:ℝ) ≤ (w:ℝ)*n-_+(w:ℝ)*ℓ
    nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) w) (Nat.cast_nonneg (α:=ℝ) ℓ)]
  have sub : B⊆F := union_subset (filter_subset ..) (filter_subset ..)
  have valid : IsOddtown ℓ B := ⟨fun A ha => odd.1 A (sub ha),
    fun A ha X hx => odd.2 A (sub ha) X (sub hx)⟩
  have cap := bad_column_union hn pos valid ib.le jb.le
    (fun U G h => by simpa using trivial_bound pos h)
  have partition : F ⊆ O∪B := by
    intro A ha
    by_cases a : i^(ℓ.factorization i)∣A.card
    · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨ha,a⟩))
    by_cases b : j^(ℓ.factorization j)∣A.card
    · exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨ha,b⟩))
    exact mem_union_left _ (mem_inter.mpr ⟨mem_filter.mpr ⟨ha,a⟩,mem_filter.mpr ⟨ha,b⟩⟩)
  have all_ : (F.card:ℝ)≤O.card+B.card := by exact_mod_cast (card_le_card partition).trans (card_union_le ..)
  change (B.card:ℝ) ≤ (w:ℝ)*_ at cap
  change (F.card:ℝ) ≤ (w:ℝ)*n-_+(w:ℝ)*ℓ
  have tw : (2:ℝ)≤w := by exact_mod_cast t
  nlinarith [lt_of_not_ge rich,mul_nonneg (sub_nonneg.mpr tw)
    (Real.rpow_nonneg (Nat.cast_nonneg (α:=ℝ) n) (1/5:ℝ))]

end
end Oddtown
