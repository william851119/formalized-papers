import HypergraphJoints.FlatRanks
import TightJoints.Varieties.WeightedBalance

namespace HypergraphJoints.Pattern.Configuration
open Finset Filter Real Function
open KKEntropy.Questions.FlatCounts.Balance (lower)
open scoped Classical Topology
noncomputable section
variable {d r : ℕ} {K P : Type*} [Field K] [Fintype P] {H : Pattern d r}
    {L : Fin r → Type*} (C : Configuration K H P L)

def capacity (n : ℕ) (i : Fin r) := (n + H.dim i).choose (H.dim i)

theorem capacity_pos (n : ℕ) (i : Fin r) : 0 < capacity (H:=H) n i := Nat.choose_pos (Nat.le_add_left ..)

theorem ranks_sum (tag : P→ℕ) (inj : Injective tag) (a : P→ℤ) (n : ℕ) (i : Fin r) (l : L i) :
    (∑ p,C.rankCount tag a n p i l) = if (C.sites i l).Nonempty then capacity (H:=H) n i else 0 := by
  split
  · exact C.lemma4_1 tag inj a n i l ‹_›
  · have off (p : P) : p∉C.sites i l := fun h => ‹¬(C.sites i l).Nonempty› ⟨p,h⟩
    simp [rankCount,off]

theorem rank_capacity (tag : P→ℕ) (inj : Injective tag) (a : P→ℤ) (n : ℕ) (p : P) (i : Fin r) (l : L i) :
    C.rankCount tag a n p i l ≤ capacity (H:=H) n i := by
  apply (single_le_sum (f:=fun q => C.rankCount tag a n q i l) (fun _ _ => Nat.zero_le _) (mem_univ p)).trans
  rw [C.ranks_sum tag inj]
  split <;> omega

theorem ranks_high (tag : P→ℕ) (a : P→ℤ) (n : ℕ) (S : Finset P) {p : P} (yes : p∈S) (i : Fin r) (l : L i) :
    C.rankCount tag (lower a S 1) n p i l ≤ C.rankCount tag a n p i l := by
  by_cases hp : p∈C.sites i l
  · apply C.lemma4_3 _ _ _ _ _ _ ⟨p,hp⟩
    intro q
    change lower a S 1 p-lower a S 1 q.val ≤ a p-a q.val
    by_cases h : q.val∈S <;> simp [lower,yes,h]
  · simp [rankCount,hp]

theorem ranks_low (tag : P→ℕ) (a : P→ℤ) (n : ℕ) (S : Finset P) {p : P} (no : p∉S) (i : Fin r) (l : L i) :
    C.rankCount tag a n p i l ≤ C.rankCount tag (lower a S 1) n p i l := by
  by_cases hp : p∈C.sites i l
  · apply C.lemma4_3 _ _ _ _ _ _ ⟨p,hp⟩
    intro q
    change a p-a q.val ≤ lower a S 1 p-lower a S 1 q.val
    by_cases h : q.val∈S <;> simp [lower,no,h]; omega
  · simp [rankCount,hp]

theorem ranks_exhaust (tag : P→ℕ) (a : P→ℤ) (n : ℕ) (S : Finset P) {p q : P} (yes : p∈S) (no : q∉S)
    (i : Fin r) (l : L i) (hp : C.point p∈C.flat i l) (hq : C.point q∈C.flat i l) :
    ∃ t,C.rankCount tag (lower a S t) n p i l = 0 := by
  let t := (a p-a q+(n:ℤ)).toNat+1
  refine ⟨t,C.lemma4_2 tag (lower a S t) n i l
    ⟨p,mem_filter.mpr ⟨mem_univ _,hp⟩⟩ ⟨q,mem_filter.mpr ⟨mem_univ _,hq⟩⟩ ?_⟩
  change lower a S t p < lower a S t q - n
  simp [lower,yes,no,t]; omega

def fraction (tag : P→ℕ) (a : P→ℤ) (n : ℕ) (p : P) (z : Σi,L i) : ℝ :=
  (C.rankCount tag a n p z.1 z.2:ℝ) / (capacity (H:=H) n z.1:ℝ)

theorem fraction_mem (tag : P→ℕ) (inj : Injective tag) (a : P→ℤ) (n : ℕ) (p : P) :
    C.fraction tag a n p ∈ Set.Icc (0 : (Σi,L i)→ℝ) (fun _ => 1) := by
  refine ⟨fun z => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),fun z => ?_⟩
  apply (div_le_one (Nat.cast_pos.mpr (capacity_pos n z.1))).mpr
  exact Nat.cast_le.mpr (C.rank_capacity tag inj a n p z.1 z.2)

end
end HypergraphJoints.Pattern.Configuration
