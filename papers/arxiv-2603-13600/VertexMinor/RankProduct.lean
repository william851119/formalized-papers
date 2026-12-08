import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

namespace VertexMinor.RankProduct
open Finset Real
noncomputable section

/-- The two factors in MacWilliams's exact formula as printed in Remark 2.3.
Using the zero factor at i=n also makes sense when the requested rank exceeds n. -/
def falling (n a : ℕ) : ℝ := ∏i∈range a,((2:ℝ)^(n-i)-1)
def coefficient (b : ℕ) : ℝ := ∏i∈range b,(2:ℝ)^(2*i)/((2:ℝ)^(2*i+2)-1)
def evenCount (n b : ℕ) : ℝ := coefficient b * falling n (2*b)

@[simp] theorem even_zero (n : ℕ) : evenCount n 0=1 := by simp [evenCount,coefficient,falling]

theorem falling_succ (n a : ℕ) : falling n (a+1)=falling n a*((2:ℝ)^(n-a)-1) := by
  simp [falling,prod_range_succ]

theorem falling_head (n a : ℕ) : falling (n+1) (a+1)=falling n a*((2:ℝ)^(n+1)-1) := by
  simp [falling,prod_range_succ']

theorem outside {n a : ℕ} (more : n<a) : falling n a=0 := by
  exact prod_eq_zero (mem_range.mpr more) (by simp)

theorem coefficient_succ (b : ℕ) : coefficient (b+1) =
    coefficient b * ((2:ℝ)^(2*b)/((2:ℝ)^(2*b+2)-1)) := by rw [coefficient,prod_range_succ]; rfl

private theorem den_pos (b : ℕ) : 0 < (2:ℝ)^(2*b+2)-1 := by
  exact sub_pos.mpr (one_lt_pow₀ (by norm_num) (by omega))

/-- The exact product has the same one-vertex extension recurrence as the finite graph count. -/
theorem even_recurrence {n b : ℕ} (room : 2*b+1≤n) :
    evenCount (n+1) (b+1)=(2:ℝ)^(2*b+2)*evenCount n (b+1)+
      ((2:ℝ)^n-(2:ℝ)^(2*b))*evenCount n b := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le room
  let a := 2*b
  change evenCount (a+1+j+1) (b+1)=_+_
  simp only [evenCount,coefficient_succ,show 2*(b+1)=a+2 by dsimp [a]; omega]
  rw [falling_head,falling_succ,falling_succ (a+1+j) (a+1),falling_succ]
  have d₁ : a+1+j-a=j+1 := by omega
  have d₂ : a+1+j-(a+1)=j := by omega
  change _=(2:ℝ)^(a+2)*_+((2:ℝ)^(a+1+j)-(2:ℝ)^a)*_
  rw [d₁,d₂]
  have den : (2:ℝ)^(a+2)-1≠0 := (den_pos b).ne'
  change _*((2:ℝ)^a/((2:ℝ)^(a+2)-1))*_=_
  field_simp [den,show (2:ℝ)^(2*b+2)-1≠0 from (den_pos b).ne']
  dsimp only [a]
  simp only [pow_add,pow_one]
  ring

/-- Recover all odd-rank and even-rank counts from the bordered-matrix recurrence. -/
theorem of_recurrence (N : ℕ→ℕ→ℕ) (zero : ∀n,N n 0=1) (one : ∀n,N n 1=0)
    (too_large : ∀n a,n<a → N n a=0)
    (succ : ∀n a,N (n+1) (a+2)=2^(a+2)*N n (a+2)+(2^n-2^a)*N n a) :
    (∀ n b,N n (2*b+1)=0) ∧ (∀n b,(N n (2*b):ℝ)=evenCount n b) := by
  constructor
  · intro n
    induction n with
    | zero => intro b; exact too_large _ _ (by omega)
    | succ n ih =>
      intro b
      cases b with
      | zero => simpa using one (n+1)
      | succ b =>
        rw [show 2*(b+1)+1=(2*b+1)+2 by omega,succ]
        simp only [←show 2*(b+1)+1=2*b+1+2 by omega,ih,mul_zero,add_zero]
  · intro n
    induction n with
    | zero =>
      intro b
      cases b with
      | zero => simp [zero]
      | succ b => rw [too_large _ _ (by omega),evenCount,outside (by omega)]; simp
    | succ n ih =>
      intro b
      cases b with
      | zero => simp [zero]
      | succ b =>
        by_cases high : n+1<2*(b+1)
        · rw [too_large _ _ high,evenCount,outside high]; simp
        · have room : 2*b+1≤n := by omega
          have ex := succ n (2*b)
          rw [←show 2*(b+1)=2*b+2 by omega] at ex
          rw [ex,even_recurrence room]
          have le : (2:ℕ)^(2*b)≤2^n := Nat.pow_le_pow_right (by decide) (by omega)
          push_cast [Nat.cast_sub le]
          rw [ih,ih]
          congr 2

end
end VertexMinor.RankProduct
