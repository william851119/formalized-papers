import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Real.Archimedean
import Mathlib.Algebra.BigOperators.Fin

namespace ConvexHoles
open Finset
noncomputable section
open scoped Classical

/-- The numerical order on fixed-length binary words is their lexicographic order. -/
abbrev BinaryWord (m : ℕ) := Fin (2^m)
abbrev BinaryPoint (d m : ℕ) := Fin d → BinaryWord m

structure Prefix where
  len : ℕ
  addr : BinaryWord len
  deriving DecidableEq

namespace Prefix
def empty : Prefix := ⟨0, 0⟩

/-- Retain the first k digits of a word. -/
def ofWord {m : ℕ} (k : ℕ) (hk : k ≤ m) (x : BinaryWord m) : Prefix :=
  ⟨k, ⟨x.val / 2^(m-k), (Nat.div_lt_iff_lt_mul (by positivity)).mpr (by
    simpa only [←pow_add, Nat.add_sub_of_le hk] using x.isLt)⟩⟩

def parent (p : Prefix) : Prefix := ofWord (p.len-1) (by omega) p.addr

def Matches {m : ℕ} (p : Prefix) (x : BinaryWord m) : Prop :=
  p.len ≤ m ∧ x.val / 2^(m-p.len) = p.addr.val

@[simp] theorem empty_matches {m : ℕ} (x : BinaryWord m) : empty.Matches x := by
  exact ⟨by simp [empty], by simp [empty, Nat.div_eq_of_lt x.isLt]⟩

@[simp] theorem matches_ofWord {m : ℕ} (k : ℕ) (hk : k ≤ m) (x : BinaryWord m) :
    (ofWord k hk x).Matches x := ⟨hk, rfl⟩

theorem shorten {m : ℕ} {p : Prefix} {x : BinaryWord m} (hx : p.Matches x)
    (k : ℕ) (hk : k ≤ p.len) : (ofWord k hk p.addr).Matches x := by
  refine ⟨hk.trans hx.1, ?_⟩
  change x.val / 2^(m-k) = p.addr.val / 2^(p.len-k)
  rw [← hx.2, Nat.div_div_eq_div_mul, ← pow_add,
    show m - p.len + (p.len-k) = m-k by have := hx.1; omega]

theorem matches_parent {m : ℕ} {p : Prefix} {x : BinaryWord m}
    (hx : p.Matches x) : p.parent.Matches x := shorten hx _ _

end Prefix

def prefixCell {d m : ℕ} (Y : Finset (BinaryPoint d m)) (a : Fin d → Prefix) :
    Finset (BinaryPoint d m) := Y.filter (fun y => ∀ i, (a i).Matches (y i))

def CoordinateInjective {d m : ℕ} (Y : Finset (BinaryPoint d m)) : Prop :=
  ∀ i : Fin d, Set.InjOn (fun y : BinaryPoint d m => y i) (Y : Set (BinaryPoint d m))

/-- The binary almost net obtained by assigning distinct suffixes in each coordinate. -/
structure BinaryAlmostNet {d m : ℕ} (Y : Finset (BinaryPoint d m))
    (n : ℕ) (T ε : ℝ) : Prop where
  positive : 0 < T
  nonneg : 0 ≤ ε
  small : ε < 1
  size : (Y.card : ℝ) = (2:ℝ)^n*T
  injective : CoordinateInjective Y
  boxes : ∀ a : Fin d → Prefix, (∑ i, (a i).len) ≤ n →
    (2:ℝ)^(n-∑ i, (a i).len)*((1-ε)*T) ≤ (prefixCell Y a).card ∧
    ((prefixCell Y a).card:ℝ) ≤ (2:ℝ)^(n-∑ i, (a i).len)*((1+ε)*T)

/-- Definition 9. Coordinate zero is the coordinate in which an interior
witness must lie strictly between two selected words. -/
def IsGood {d m : ℕ} (Y : Finset (BinaryPoint (d+1) m)) (q : ℕ) : Prop :=
  CoordinateInjective Y ∧
  ∀ (a : Fin d → Prefix) (Z : Finset (BinaryPoint (d+1) m)), Z ⊆ Y → Z.card = q+1 →
    (∀ z ∈ Z, ∀ i, (a i).parent.Matches (z i.succ)) →
    ∃ y ∈ Y, (∀ i, (a i).Matches (y i.succ)) ∧
      ∃ x ∈ Z, ∃ z ∈ Z, x 0 < y 0 ∧ y 0 < z 0

end
end ConvexHoles
