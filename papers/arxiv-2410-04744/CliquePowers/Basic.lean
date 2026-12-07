import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Tactic.FieldSimp

namespace CliquePowers

open Finset

noncomputable section

/-- Descending product, also for nonintegral parameters. -/
def falling (x : ℝ) (k : ℕ) : ℝ := ∏ i ∈ range k, (x - i)

def realChoose (x : ℝ) (k : ℕ) : ℝ := falling x k / k.factorial

def graphRatio (t : ℕ) (p x : ℝ) : ℝ := realChoose x t / (x * (x - 1) ^ p)

def hyperRatio (t r j : ℕ) (p x : ℝ) : ℝ :=
  realChoose x t / (realChoose x j * realChoose (x - j) (r - j) ^ p)

variable {V : Type*} [Fintype V] [DecidableEq V]

def cliqueCount (G : SimpleGraph V) [DecidableRel G.Adj] (t : ℕ) : ℕ :=
  (G.cliqueFinset t).card

def degreePower (G : SimpleGraph V) [DecidableRel G.Adj] (p : ℝ) : ℝ :=
  ∑ v : V, (G.degree v : ℝ) ^ p

def degreeNorm (G : SimpleGraph V) [DecidableRel G.Adj] (p : ℝ) : ℝ :=
  degreePower G p ^ (1 / p)

def Uniform (H : Finset (Finset V)) (r : ℕ) : Prop :=
  ∀ e ∈ H, e.card = r

def hyperCliques (H : Finset (Finset V)) (r t : ℕ) : Finset (Finset V) :=
  (univ.powersetCard t).filter fun s => s.powersetCard r ⊆ H

def codegree (H : Finset (Finset V)) (s : Finset V) : ℕ :=
  (H.filter fun e => s ⊆ e).card

def hyperPower (H : Finset (Finset V)) (j : ℕ) (p : ℝ) : ℝ :=
  ∑ s ∈ (univ : Finset V).powersetCard j, (codegree H s : ℝ) ^ p

def hyperNorm (H : Finset (Finset V)) (j : ℕ) (p : ℝ) : ℝ :=
  hyperPower H j p ^ (1 / p)

@[simp] theorem falling_zero (x : ℝ) : falling x 0 = 1 := by simp [falling]

theorem falling_succ (x : ℝ) (k : ℕ) : falling x (k+1) = falling x k * (x-k) :=
  prod_range_succ _ _

theorem falling_natCast (n k : ℕ) : falling n k = (n.descFactorial k : ℝ) := by
  by_cases h : k ≤ n
  · rw [falling, Nat.descFactorial_eq_prod_range, Nat.cast_prod]
    exact prod_congr rfl fun i hi => (Nat.cast_sub (by grind)).symm
  · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega), Nat.cast_zero]
    exact prod_eq_zero (mem_range.mpr (by omega : n < k)) (sub_self _)

@[simp] theorem realChoose_natCast (n k : ℕ) : realChoose n k = (n.choose k : ℝ) := by
  rw [realChoose, falling_natCast, Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
  field_simp

end
end CliquePowers
