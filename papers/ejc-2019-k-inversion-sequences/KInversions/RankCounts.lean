import KInversions.RankInsertion
import Mathlib.Order.Interval.Finset.Fin

namespace KInversions
open Finset

private def smaller {n : ℕ} (p : Equiv.Perm (Fin n)) (i : Fin n) :=
  univ.filter (fun j => j<i ∧ p j < p i)

private theorem count_old {n : ℕ} (p : Equiv.Perm (Fin n)) (r : Fin (n+1)) (i : Fin n) :
    (smaller (insertRank p r) i.castSucc).card = (smaller p i).card := by
  have setEq : smaller (insertRank p r) i.castSucc = (smaller p i).map Fin.castSuccEmb := by
    ext z
    refine Fin.lastCases ?_ (fun j => ?_) z
    · simp [smaller,Finset.mem_map,not_lt_of_ge i.castSucc_lt_last.le]
    · simp [smaller,Finset.mem_map]
  rw [setEq,card_map]

private theorem count_last {n : ℕ} (p : Equiv.Perm (Fin (n+1))) :
    (smaller p (Fin.last n)).card = (p (Fin.last n)).val := by
  have e : (smaller p (Fin.last n)).map p.toEmbedding = Iio (p (Fin.last n)) := by
    ext z
    simp only [mem_map,smaller,mem_filter,mem_univ,true_and,Equiv.coe_toEmbedding,mem_Iio]
    constructor
    · rintro ⟨x,⟨_,hx⟩,rfl⟩
      exact hx
    · intro h
      refine ⟨p.symm z,⟨?_,by simpa using h⟩,p.apply_symm_apply _⟩
      apply lt_of_le_of_ne (Fin.le_last _)
      intro bad
      exact h.ne (by simpa only [p.apply_symm_apply] using congrArg p bad)
  rw [←card_map (f:=p.toEmbedding),e,Fin.card_Iio]

/-- Each bottom entry of Algorithm B is the number of earlier, smaller letters.
This identifies its complement with the usual inversion-sequence coordinate. -/
theorem permutationRank_countLess {n : ℕ} (p : Equiv.Perm (Fin n)) (i : Fin n) :
    (permutationRanks p i).val = (univ.filter (fun j => j<i ∧ p j<p i)).card := by
  change _ = (smaller p i).card
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa [permutationRanks] using (count_last p).symm
    · simp only [permutationRanks,Fin.lastCases_castSucc]
      rw [ih]
      simpa only [insert_removeRank] using (count_old (removeRank p) (p (Fin.last n)) j).symm

end KInversions
