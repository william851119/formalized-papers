import BrownErdosSos.NibbleDegrees
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace BrownErdosSos.Nibble
open Finset Real
open scoped Classical
noncomputable section
variable {X I : Type*} {H : Factors X I} {h k C D : ℕ}

def risk (H : Factors X I) (D : ℕ) (i : I) : ℝ := if H.resource i then 0 else (2/(D:ℝ))^((H.scope i).card-1)
def safeRate (a : ℝ) (h k C : ℕ) : ℝ := a^h*exp (-(2*(k+1:ℝ)*C*2^k))

theorem exp_small {x : ℝ} (low : 0≤x) (high : x≤1/2) : exp (-(2*x))≤1-x := by
  rw [exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)]
  have e := add_one_le_exp (2*x)
  nlinarith [mul_le_mul_of_nonneg_right e (by linarith : 0≤1-x),mul_nonneg low (by linarith : 0≤1-2*x)]

theorem total_risk (bounds : DegreeBounds H h k C D) {x : X} (hx : x∈H.edges) (dp : 0<D) :
    ∑i∈H.incident x,risk H D i ≤ (k+1:ℝ)*C*2^k := by
  let tag (i : I) := if H.resource i then 0 else (H.scope i).card
  have maps (i : I) (hi : i∈H.incident x) : tag i∈range (k+1) := by
    cases res : H.resource i
    · exact mem_range.mpr (Nat.lt_succ_of_le (by simpa [tag,res] using (bounds.arity i (mem_filter.mp hi).1 res).2))
    · simp [tag,res]
  have each (j : ℕ) (hj : j∈range (k+1)) :
      ∑i∈(H.incident x).filter (fun i=>tag i=j),risk H D i ≤ (C:ℝ)*2^k := by
    let bucket := (H.incident x).filter (fun i=>tag i=j)
    by_cases low : 2≤j
    · have eq : bucket=H.level x j := by
        ext i
        simp only [bucket,Factors.level,mem_filter]
        cases res : H.resource i <;> simp [tag,res,show 0≠j by omega]
      have replace : ∀i∈bucket,risk H D i=(2/(D:ℝ))^(j-1) := by
        intro i hi
        rw [eq] at hi
        obtain ⟨_,res,size⟩ := mem_filter.mp hi
        simp [risk,res,size]
      have le := bounds.level x hx j low (Nat.lt_succ_iff.mp (mem_range.mp hj))
      rw [←eq] at le
      have cast : (bucket.card:ℝ)≤C*(D:ℝ)^(j-1) := by exact_mod_cast le
      change ∑i∈bucket,risk H D i≤_
      rw [sum_congr rfl replace,sum_const,nsmul_eq_mul]
      calc _ ≤ (C*(D:ℝ)^(j-1))*(2/D)^(j-1) := mul_le_mul_of_nonneg_right cast (by positivity)
           _ = C*(2:ℝ)^(j-1) := by rw [mul_assoc,←mul_pow,show (D:ℝ)*(2/D)=2 by field_simp]
           _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by have := mem_range.mp hj; omega)) (by positivity)
    · have zero (i : I) (hi : i∈bucket) : risk H D i=0 := by
        obtain ⟨inc,eq⟩ := mem_filter.mp hi
        cases res : H.resource i
        · have bound := (bounds.arity i (mem_filter.mp inc).1 res).1
          simp [tag,res] at eq
          omega
        · simp [risk,res]
      change ∑i∈bucket,risk H D i≤_
      rw [sum_eq_zero zero]; positivity
  rw [←sum_fiberwise_of_maps_to maps (risk H D)]
  simpa [mul_assoc] using sum_le_card_nsmul _ _ _ each

/-- One factor per resource, and uniformly bounded total risk from all conflicts.
The lower bound is independent of the sampled degree D. -/
theorem product_probability (bounds : DegreeBounds H h k C D) {x : X} (hx : x∈H.edges) (large : 4≤D)
    {a : ℝ} (a0 : 0≤a) (a1 : a≤1) (p : I→ℝ)
    (res : ∀i∈H.incident x,H.resource i=true → a≤p i)
    (conf : ∀i∈H.incident x,H.resource i=false → 1-risk H D i≤p i) :
    safeRate a h k C ≤∏i∈H.incident x,p i := by
  let fac (i : I) := if H.resource i then a else 1
  let E := H.incident x
  have prodA : (∏i∈E,fac i)=a^(H.resources x).card := by
    simp only [fac,prod_ite,prod_const_one,mul_one,prod_const,E,Factors.resources]
  have A : a^h≤∏i∈E,fac i := by rw [prodA]; exact pow_le_pow_of_le_one a0 a1 (bounds.resources x hx)
  have dp : 0<D := by omega
  have D4 : (4:ℝ)≤D := by exact_mod_cast large
  have part (i : I) (hi : i∈E) : fac i*exp (-(2*risk H D i)) ≤ p i := by
    cases mode : H.resource i
    · have b : 2/(D:ℝ)≤1/2 := (div_le_iff₀ (by positivity)).mpr (by linarith)
      have d : 2/(D:ℝ)≤1 := by linarith
      have low := (bounds.arity i (mem_filter.mp hi).1 mode).1
      have r : risk H D i≤1/2 := by
        rw [risk,if_neg (by simp [mode])]
        exact (pow_le_pow_of_le_one (by positivity) d (show 1≤(H.scope i).card-1 by omega)).trans (by simpa using b)
      simpa [fac,mode] using (exp_small (by simp [risk,mode]; positivity) r).trans (conf i hi mode)
    · simpa [fac,risk,mode] using res i hi mode
  have sum : -(2*(k+1:ℝ)*C*2^k)≤∑i∈E,-(2*risk H D i) := by
    rw [sum_neg_distrib,←mul_sum]
    linarith [total_risk bounds hx dp]
  calc safeRate a h k C ≤ (∏i∈E,fac i)*exp (∑i∈E,-(2*risk H D i)) :=
         mul_le_mul A (exp_le_exp.mpr sum) (exp_pos _).le (prod_nonneg (fun i _=>by dsimp [fac]; split <;> positivity))
       _ = ∏i∈E,fac i*exp (-(2*risk H D i)) := by rw [exp_sum,prod_mul_distrib]
       _ ≤ _ := prod_le_prod (fun i _=>mul_nonneg (by dsimp [fac]; split <;> positivity) (exp_pos _).le) part

end
end BrownErdosSos.Nibble
