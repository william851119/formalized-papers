import KInversions.RankInsertion
import Mathlib.Data.Finset.Card

namespace KInversions
open Finset
variable {n : ℕ}

noncomputable def permRecordValues (π : Equiv.Perm (Fin n)) : Finset (Fin n) :=
  (leftMinSet π).map π.toEmbedding

noncomputable def permAscValues (π : Equiv.Perm (Fin n)) : Finset (Fin n) := by
  classical
  exact univ.filter (fun v => ∃ i : Fin n, (π.symm v).val = i.val + 1 ∧ π i < v)

@[simp] theorem mem_permRecordValues (π : Equiv.Perm (Fin n)) (i : Fin n) :
    π i ∈ permRecordValues π ↔ LeftMin π i := by
  simp [permRecordValues, mem_leftMinSet]

@[simp] theorem mem_permAscValues (π : Equiv.Perm (Fin n)) (j : Fin n) :
    π j ∈ permAscValues π ↔ ∃ i : Fin n, j.val = i.val + 1 ∧ π i < π j := by
  classical
  simp [permAscValues]

theorem card_permAscValues (π : Equiv.Perm (Fin n)) :
    (permAscValues π).card = (permAscSet π).card := by
  classical
  let next (i : Fin n) (hi : i ∈ permAscSet π) : Fin n :=
    ⟨i.val+1, by obtain ⟨j, h, _⟩ := mem_ascPositions.mp hi; omega⟩
  symm
  apply card_bij (fun i hi => π (next i hi))
  · intro i hi
    obtain ⟨j, e, h⟩ := mem_ascPositions.mp hi
    have eq : next i hi = j := Fin.ext e.symm
    exact (mem_permAscValues π _).2 ⟨i, rfl, eq ▸ h⟩
  · intro i hi j hj eq
    have e := congrArg Fin.val (π.injective eq)
    exact Fin.ext (Nat.add_right_cancel e)
  · intro v hv
    obtain ⟨i, e, asc⟩ := (mem_permAscValues π (π.symm v)).1 (by simpa using hv)
    have hi : i ∈ permAscSet π := mem_ascPositions.mpr ⟨_, e, asc⟩
    refine ⟨i, hi, ?_⟩
    have eq : next i hi = π.symm v := Fin.ext e.symm
    simp [eq]

theorem record_not_ascValue (π : Equiv.Perm (Fin n)) (i : Fin n) (h : LeftMin π i) :
    π i ∉ permAscValues π := by
  intro m
  obtain ⟨j, e, asc⟩ := (mem_permAscValues π i).mp m
  exact (h j (by change j.val < i.val; omega)).not_gt asc

/-- Insert the new largest value at gap r, shifting later positions to the right. -/
def insertLargest (π : Equiv.Perm (Fin n)) (r : Fin (n+1)) : Equiv.Perm (Fin (n+1)) :=
  (insertRank π.symm r).symm

@[simp] theorem insertLargest_at (π : Equiv.Perm (Fin n)) (r : Fin (n+1)) :
    insertLargest π r r = Fin.last n := (insertRank π.symm r).symm_apply_eq.mpr (insertRank_last ..).symm

@[simp] theorem insertLargest_old (π : Equiv.Perm (Fin n)) (r : Fin (n+1)) (i : Fin n) :
    insertLargest π r (r.succAbove i) = (π i).castSucc := by
  apply (insertRank π.symm r).symm_apply_eq.mpr
  simp

theorem insertLargest_old_record (π : Equiv.Perm (Fin n)) (r : Fin (n+1)) (i : Fin n) :
    LeftMin (insertLargest π r) (r.succAbove i) ↔ LeftMin π i := by
  constructor
  · intro h j hj
    have z := h (r.succAbove j) (Fin.succAbove_lt_succAbove_iff.mpr hj)
    simpa using z
  · intro h u hu
    by_cases e : u = r
    · subst u
      simp
    obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq e
    simpa using h j (Fin.succAbove_lt_succAbove_iff.mp hu)

theorem insertLargest_new_record (π : Equiv.Perm (Fin n)) (r : Fin (n+1)) :
    LeftMin (insertLargest π r) r ↔ r = 0 := by
  constructor
  · intro h
    by_contra e
    have lt := h 0 (Fin.pos_iff_ne_zero.mpr e)
    rw [insertLargest_at] at lt
    exact (Fin.le_last _).not_gt lt
  · rintro rfl j hj
    exact (Fin.not_lt_zero j hj).elim

end KInversions
