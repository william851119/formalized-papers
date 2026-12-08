import BrownErdosSos.IndependentCoordinates
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

namespace BrownErdosSos
open Finset EvenDegeneracy.Random CliquePowers.Entropy
open scoped Classical
noncomputable section
variable {Ω A : Type*} [Fintype Ω] [Fintype A]

theorem moment_expansion (P : Law Ω) (X : A→Ω→ℝ) (q : ℕ) :
    mean P (fun x=>(∑a,X a x)^q) =
      ∑f : Fin q→A,mean P (fun x=>∏i,X (f i) x) := by
  classical
  have expand (x : Ω) : (∑a,X a x)^q=∑f : Fin q→A,∏i,X (f i) x := by
    simpa using Fintype.prod_sum (fun (_ : Fin q) a=>X a x)
  simp only [mean,expand,mul_sum]
  rw [sum_comm]

/-- Centered factors with a support disjoint from all other factors
vanish. Each remaining product contributes at most one. -/
theorem moment_count (P : Law Ω) (X : A→Ω→ℝ) (q : ℕ)
    (bounded : ∀a x,|X a x|≤1) (survivors : Finset (Fin q→A))
    (zero : ∀ f,f∉survivors→mean P (fun x=>∏i,X (f i) x)=0) :
    mean P (fun x=>(∑a,X a x)^q) ≤ survivors.card := by
  classical
  rw [moment_expansion,←sum_subset (subset_univ survivors) (fun f _ h=>zero f h)]
  have upper (f : Fin q→A) : mean P (fun x=>∏i,X (f i) x) ≤ 1 := by
    rw [←mean_const P 1]
    apply sum_le_sum
    intro x _
    apply mul_le_mul_of_nonneg_left _ (P.nonneg _)
    refine (le_abs_self _).trans ?_
    rw [abs_prod]
    exact prod_le_one (fun _ _=>abs_nonneg _) (fun i _=>bounded (f i) x)
  simpa using sum_le_sum (s:=survivors) fun f _=>upper f

theorem moment_tail (P : Law Ω) (F : Ω→ℝ) (h : ℕ) (L : ℝ) (pos : 0<L) :
    prob P (fun x=>L≤|F x|)*L^(2*h)≤mean P (fun x=>(F x)^(2*h)) := by
  rw [prob,sum_mul]
  refine sum_le_sum fun x _=>?_
  by_cases large : L≤|F x|
  · rw [if_pos large]
    apply mul_le_mul_of_nonneg_left _ (P.nonneg x)
    have pow := pow_le_pow_left₀ pos.le large (2*h)
    simpa [pow_mul,sq_abs] using pow
  · rw [if_neg large,zero_mul]
    apply mul_nonneg (P.nonneg x)
    change 0≤F x^(2*h)
    rw [mul_comm 2 h,pow_mul]
    exact sq_nonneg _

end
end BrownErdosSos
