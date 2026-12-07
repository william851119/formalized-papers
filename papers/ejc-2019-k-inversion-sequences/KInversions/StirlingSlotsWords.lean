import KInversions.StirlingWord
import KInversions.Foata
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.List.TakeDrop

namespace KInversions
namespace Stirling
open Finset
variable {n k : ℕ} (σ : Stirling n k)

def letterAt (i : Fin σ.word.length) : Fin n := ⟨σ.word[i.val],σ.bounded _ (List.getElem_mem _)⟩

def priorCount (i : Fin σ.word.length) := (σ.word.take i.val).count (σ.letterAt i).val

theorem count_through (i : Fin σ.word.length) :
    (σ.word.take (i.val+1)).count (σ.letterAt i).val=σ.priorCount i+1 := by
  rw [List.take_succ_eq_append_getElem i.isLt,List.count_append]
  simp [priorCount,letterAt]

theorem priorCount_lt (i : Fin σ.word.length) : σ.priorCount i<k := by
  have small := List.Sublist.count_le (σ.letterAt i).val (List.take_sublist (i.val+1) σ.word)
  rw [σ.count_through i,σ.count] at small
  exact small

theorem priorCount_mono {i j : Fin σ.word.length} (lt : i<j) (eq : σ.letterAt i=σ.letterAt j) :
    σ.priorCount i<σ.priorCount j := by
  have small := List.Sublist.count_le (σ.letterAt i).val
    (List.take_prefix_take_left (l:=σ.word) (show i.val+1≤j.val from lt)).sublist
  rw [σ.count_through i,eq] at small
  exact small

def labelAt (i : Fin σ.word.length) : Fin n × Fin k :=
  (σ.letterAt i,⟨σ.priorCount i,σ.priorCount_lt i⟩)

theorem labelAt_injective : Function.Injective σ.labelAt := by
  intro i j eq
  have letter : σ.letterAt i=σ.letterAt j := congrArg Prod.fst eq
  have occ : σ.priorCount i=σ.priorCount j := congrArg (fun t : Fin n × Fin k => t.2.val) eq
  rcases lt_trichotomy i j with lt|same|gt
  · exact ((σ.priorCount_mono lt letter).ne occ).elim
  · exact same
  · exact ((σ.priorCount_mono gt letter.symm).ne occ.symm).elim

noncomputable def occurrenceEquiv : Fin σ.word.length ≃ (Fin n × Fin k) :=
  Equiv.ofBijective σ.labelAt ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨σ.labelAt_injective,by simp [σ.word_length]⟩)

/-- Standardization labels each occurrence by its letter and its preceding
number of occurrences. The resulting permutation retains the record blocks. -/
noncomputable def standardized : Equiv.Perm (Fin σ.word.length) :=
  (σ.occurrenceEquiv.trans finProdFinEquiv).trans (finCongr σ.word_length.symm)

theorem standardized_val (i : Fin σ.word.length) : (σ.standardized i).val=σ.priorCount i+k*(σ.letterAt i).val := rfl

theorem standardized_lt_letter {i j : Fin σ.word.length} (lt : σ.letterAt i<σ.letterAt j) :
    σ.standardized i<σ.standardized j := by
  rw [Fin.lt_def,σ.standardized_val,σ.standardized_val]
  calc _ < k+k*(σ.letterAt i).val := Nat.add_lt_add_right (σ.priorCount_lt _) _
       _ = k*((σ.letterAt i).val+1) := by rw [Nat.mul_succ,add_comm]
       _ ≤ k*(σ.letterAt j).val := Nat.mul_le_mul_left k lt
       _ ≤ _ := Nat.le_add_left _ _

theorem ordinary_record_at (i : Fin σ.word.length) :
    LeftMin σ.standardized i ↔ ∀ j, j < i → σ.letterAt i<σ.letterAt j := by
  constructor
  · intro h j lt
    rcases lt_trichotomy (σ.letterAt i) (σ.letterAt j) with yes|eq|gt
    · exact yes
    · have asc := σ.priorCount_mono lt eq.symm
      have opp := h j lt
      rw [Fin.lt_def,σ.standardized_val,σ.standardized_val,eq] at opp
      omega
    · exact (lt_asymm (h j lt) (σ.standardized_lt_letter gt)).elim
  · intro h j lt
    exact σ.standardized_lt_letter (h j lt)

private theorem record_index_iff (w : List ℕ) (b : ℕ) :
    WordRecord w b ↔ ∃ i : Fin w.length, w[i.val]=b ∧ ∀ j : Fin w.length, j < i → b<w[j.val] := by
  constructor
  · rintro ⟨l,r,rfl,all⟩
    let i : Fin (l++b::r).length := ⟨l.length,by simp⟩
    refine ⟨i,by simp [i],?_⟩
    intro j lt
    have hj : j.val<l.length := lt
    rw [List.getElem_append_left hj]
    exact all _ (List.getElem_mem _)
  · rintro ⟨i,eq,all⟩
    refine ⟨w.take i.val,w.drop (i.val+1),?_,?_⟩
    · rw [←eq,←List.drop_eq_getElem_cons i.isLt,List.take_append_drop]
    · intro x hx
      obtain ⟨j,hj,hx⟩ := List.getElem_of_mem hx
      have lt : j < i.val := (hj.trans_le (List.length_take_le _ _))
      exact (all ⟨j,lt.trans i.isLt⟩ lt).trans_eq (by simpa using hx)

theorem record_iff (b : Fin n) :
    WordRecord σ.word b.val ↔ ∃ i, σ.letterAt i=b ∧ LeftMin σ.standardized i := by
  rw [record_index_iff]
  apply exists_congr
  intro i
  rw [σ.ordinary_record_at]
  constructor
  · rintro ⟨e,h⟩
    exact ⟨Fin.ext e,fun j lt => (show (σ.letterAt i).val=b.val from e).trans_lt (h j lt)⟩
  · rintro ⟨e,h⟩
    exact ⟨congrArg Fin.val e,fun j lt => by have := h j lt; rw [e] at this; exact this⟩

theorem record_count_zero (i : Fin σ.word.length) (hi : LeftMin σ.standardized i) : σ.priorCount i=0 := by
  apply List.count_eq_zero.mpr
  intro mem
  obtain ⟨j,hj,eq⟩ := List.getElem_of_mem mem
  have lt : j < i.val := hj.trans_le (List.length_take_le _ _)
  have strict := (σ.ordinary_record_at i).mp hi ⟨j,lt.trans i.isLt⟩ lt
  have same : (σ.letterAt ⟨j,lt.trans i.isLt⟩).val=(σ.letterAt i).val := by
    simpa [letterAt] using eq
  exact (Fin.ne_of_lt strict) (Fin.ext same.symm)

theorem plateau_not_record (b : Fin n) (ap : WordPlateau k σ.word b.val) : ¬WordRecord σ.word b.val := by
  obtain ⟨l,r,a,lt,eq⟩ := ap
  have no : b.val∉l := by
    have cnt := σ.count b
    rw [eq] at cnt
    simp only [List.count_append,List.count_cons,List.count_replicate,beq_self_eq_true,if_true] at cnt
    apply List.count_eq_zero.mp
    omega
  rw [record_index_iff]
  intro h
  rw [eq] at h
  obtain ⟨i,atI,all⟩ := h
  let u := List.replicate k b.val ++ r
  let j : Fin (l++a::u).length := ⟨l.length,by simp⟩
  rcases lt_trichotomy i.val l.length with early|same|late
  · rw [List.getElem_append_left early] at atI
    exact no (atI ▸ List.getElem_mem early)
  · have h : i=j := Fin.ext same
    subst i
    have : a=b.val := by simpa [j] using atI
    omega
  · have less := all j late
    have : b.val<a := by simpa [j] using less
    omega

end Stirling
end KInversions
