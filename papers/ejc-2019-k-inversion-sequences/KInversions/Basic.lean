import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Defs

namespace KInversions

/-- A position `i : Fin n` stands for the paper's position `i+1`. -/
abbrev InvSeq (n k : ℕ) := (i : Fin n) → Fin (i.val*k+1)

/-- Colors and bottom-row ranks are numbered from zero. Rank zero forces color zero. -/
abbrev Column (j k : ℕ) := {p : Fin k × Fin (j+1) // p.2.val=0 → p.1.val=0}
abbrev ArrayCode (n k : ℕ) := (i : Fin n) → Column i.val k

noncomputable instance (j k : ℕ) : Fintype (Column j k) := by
  classical
  exact Fintype.ofFinite _

def LeftMin {n : ℕ} (π : Equiv.Perm (Fin n)) (i : Fin n) :=
  ∀ j, j < i → π i < π j

/-- A block-colored permutation retains a color for each value of the permutation. -/
@[ext] structure BlockPerm (n k : ℕ) where
  perm : Equiv.Perm (Fin n)
  color : Fin n → Fin k
  color_min : ∀ i, LeftMin perm i → (color (perm i)).val=0

noncomputable instance {n k : ℕ} : Fintype (BlockPerm n k) := by
  classical
  let e : BlockPerm n k ≃ (Σ π : Equiv.Perm (Fin n),
      {c : Fin n → Fin k // ∀ i, LeftMin π i → (c (π i)).val=0}) :=
    ⟨fun b => ⟨b.perm,b.color,b.color_min⟩,fun s => ⟨s.1,s.2.1,s.2.2⟩,
      fun _ => rfl,fun _ => rfl⟩
  exact Fintype.ofEquiv _ e.symm

noncomputable def ascPositions {n : ℕ} (r : Fin n → Fin n → Prop) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (fun i => ∃ j, j.val=i.val+1 ∧ r i j)

/-- Strict normalized ascent, with the positive denominators cross-multiplied. -/
noncomputable def invAscSet {n k : ℕ} (e : InvSeq n k) :=
  ascPositions (fun i j => (e i).val*(j.val*k+1) < (e j).val*(i.val*k+1))

def LexAsc (c b c' b' : ℕ) : Prop := c<c' ∨ c=c' ∧ b<b'

noncomputable def arrayAscSet {n k : ℕ} (A : ArrayCode n k) :=
  ascPositions (fun i j => LexAsc (A i).1.1 (A i).1.2 (A j).1.1 (A j).1.2)

noncomputable def permAscSet {n : ℕ} (π : Equiv.Perm (Fin n)) :=
  ascPositions (fun i j => π i < π j)

noncomputable def coloredAscSet {n k : ℕ} (B : BlockPerm n k) :=
  ascPositions (fun i j => LexAsc (B.color (B.perm i)) (B.perm i) (B.color (B.perm j)) (B.perm j))

noncomputable def leftMinSet {n : ℕ} (π : Equiv.Perm (Fin n)) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (LeftMin π)

theorem mem_ascPositions {n : ℕ} {r : Fin n → Fin n → Prop} {i : Fin n} :
    i∈ascPositions r ↔ ∃ j, j.val=i.val+1 ∧ r i j := by
  classical
  simp [ascPositions]

theorem mem_leftMinSet {n : ℕ} {π : Equiv.Perm (Fin n)} {i : Fin n} :
    i∈leftMinSet π ↔ LeftMin π i := by classical simp [leftMinSet]

end KInversions
