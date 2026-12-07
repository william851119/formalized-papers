import KInversions.Basic
import Mathlib.Data.List.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Ring.Nat

namespace KInversions
open Finset

/-- A k-Stirling word on values 0,...,n−1. The forbidden subsequence
means that a smaller letter cannot occur between two equal letters. -/
@[ext] structure Stirling (n k : ℕ) where
  word : List ℕ
  bounded : ∀ x∈word,x<n
  count : ∀ i : Fin n,word.count i.val=k
  nested : ∀ a b : ℕ,a<b → ¬[b,a,b].Sublist word

/-- A value that is smaller than every entry preceding one occurrence. -/
def WordRecord (w : List ℕ) (b : ℕ) : Prop :=
  ∃ l r : List ℕ, w=l++b::r ∧ ∀ x∈l,b<x

/-- A run of k equal letters immediately preceded by a smaller letter.
The predecessor is an actual entry of the word. -/
def WordPlateau (k : ℕ) (w : List ℕ) (b : ℕ) : Prop :=
  ∃ (l r : List ℕ) (a : ℕ), a<b ∧ w=l++a::(List.replicate k b++r)

noncomputable def stirRecordValues {n k : ℕ} (σ : Stirling n k) : Finset (Fin n) := by
  classical exact univ.filter (fun b => WordRecord σ.word b.val)

noncomputable def stirAscPlateauValues {n k : ℕ} (σ : Stirling n k) : Finset (Fin n) := by
  classical exact univ.filter (fun b => WordPlateau k σ.word b.val)

@[simp] theorem mem_stirRecordValues {n k : ℕ} {σ : Stirling n k} {b : Fin n} :
    b∈stirRecordValues σ ↔ WordRecord σ.word b.val := by classical simp [stirRecordValues]

@[simp] theorem mem_stirAscPlateauValues {n k : ℕ} {σ : Stirling n k} {b : Fin n} :
    b∈stirAscPlateauValues σ ↔ WordPlateau k σ.word b.val := by classical simp [stirAscPlateauValues]

theorem Stirling.word_length {n k : ℕ} (σ : Stirling n k) : σ.word.length=n*k := by
  have sub : σ.word.toFinset⊆range n := by
    intro x hx; exact mem_range.mpr (σ.bounded x (List.mem_toFinset.mp hx))
  have sum := sum_subset (f:=σ.word.count) sub (fun x _ no => by
    exact List.count_eq_zero.mpr (show x∉σ.word from fun h => no (List.mem_toFinset.mpr h)))
  rw [List.sum_toFinset_count_eq_length] at sum
  rw [sum]
  calc ∑ i∈range n,σ.word.count i = ∑ _∈range n,k := sum_congr rfl (fun i h => σ.count ⟨i,mem_range.mp h⟩)
       _ = _ := by rw [sum_const,card_range,nsmul_eq_mul]; rfl

instance {n k : ℕ} : Finite (Stirling n k) := by
  let encode (w : Stirling n k) (i : Fin (n*k)) : Fin n :=
    ⟨w.word[i.val]'(by rw [w.word_length]; exact i.isLt),w.bounded _ (List.getElem_mem _)⟩
  apply Finite.of_injective encode
  intro v w h
  apply Stirling.ext
  apply List.ext_getElem (v.word_length.trans w.word_length.symm)
  intro i hv hw
  exact congrArg Fin.val (congrFun h ⟨i,by simpa [v.word_length] using hv⟩)

noncomputable instance {n k : ℕ} : Fintype (Stirling n k) := Fintype.ofFinite _

instance {k : ℕ} : Unique (Stirling 0 k) where
  default := ⟨[],by simp,fun i => Fin.elim0 i,by simp⟩
  uniq σ := by apply Stirling.ext; exact List.length_eq_zero_iff.mp (by simp [σ.word_length])

end KInversions
