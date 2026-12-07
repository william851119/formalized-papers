import KInversions.RankInsertion
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace KInversions

def arrayRanks {n k : ℕ} (A : ArrayCode n k) : RankCode n := fun i => (A i).1.2

/-- Lemma 7. Attach the color of a column to the value obtained in that column. -/
def arrayToBlock {n k : ℕ} (A : ArrayCode n k) : BlockPerm n k where
  perm := rankPerm (arrayRanks A)
  color := fun v => (A ((rankPerm (arrayRanks A)).symm v)).1.1
  color_min i h := by
    rw [Equiv.symm_apply_apply]
    exact (A i).2 ((rankPerm_leftMin _ i).mp h)

@[simp] theorem arrayToBlock_color_at {n k : ℕ} (A : ArrayCode n k) (i : Fin n) :
    (arrayToBlock A).color ((arrayToBlock A).perm i) = (A i).1.1 := by
  change (A ((rankPerm (arrayRanks A)).symm (rankPerm (arrayRanks A) i))).1.1 = _
  rw [Equiv.symm_apply_apply]

def blockToArray {n k : ℕ} (B : BlockPerm n k) : ArrayCode n k := fun i =>
  ⟨(B.color (B.perm i), permutationRanks B.perm i),fun z => B.color_min i <| by
    have h := (rankPerm_leftMin _ i).mpr z
    rwa [rankPerm_permutationRanks] at h⟩

theorem blockToArray_arrayToBlock {n k : ℕ} (A : ArrayCode n k) :
    blockToArray (arrayToBlock A) = A := by
  funext i
  apply Subtype.ext
  apply Prod.ext
  · exact arrayToBlock_color_at A i
  · exact congrFun (permutationRanks_rankPerm (arrayRanks A)) i

theorem arrayToBlock_blockToArray {n k : ℕ} (B : BlockPerm n k) :
    arrayToBlock (blockToArray B) = B := by
  have pe : (arrayToBlock (blockToArray B)).perm = B.perm := rankPerm_permutationRanks B.perm
  apply BlockPerm.ext pe
  funext v
  obtain ⟨i,rfl⟩ := B.perm.surjective v
  conv_lhs => rw [←pe]
  exact arrayToBlock_color_at _ _

/-- Lemma 8. Algorithms B and B* are mutually inverse. -/
def alpha {n k : ℕ} : ArrayCode n k ≃ BlockPerm n k :=
  ⟨arrayToBlock,blockToArray,blockToArray_arrayToBlock,arrayToBlock_blockToArray⟩

theorem alpha_ascSet {n k : ℕ} (A : ArrayCode n k) :
    arrayAscSet A = coloredAscSet (alpha A) := by
  ext i
  simp only [arrayAscSet,coloredAscSet,mem_ascPositions]
  apply exists_congr
  intro j
  apply and_congr_right
  intro adj
  change LexAsc _ _ _ _ ↔ LexAsc ((arrayToBlock A).color ((arrayToBlock A).perm i)) _
    ((arrayToBlock A).color ((arrayToBlock A).perm j)) _
  rw [arrayToBlock_color_at,arrayToBlock_color_at]
  apply or_congr_right
  exact and_congr_right fun _ => (rankPerm_adjacent (arrayRanks A) i j adj).symm

theorem lemma8_sum {n k : ℕ} {R : Type*} [CommSemiring R] (x : R) :
    (∑ a : ArrayCode n k, x^(arrayAscSet a).card) = ∑ b : BlockPerm n k, x^(coloredAscSet b).card := by
  exact Fintype.sum_equiv alpha _ _ (fun a => congrArg (fun s : Finset (Fin n) => x^s.card) (alpha_ascSet a))

end KInversions
