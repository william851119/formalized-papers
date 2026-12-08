import CliquePowers.EntropyMap
import Mathlib.Data.ZMod.Basic

namespace EvenDegeneracy.Random
open Finset CliquePowers.Entropy
open scoped Classical
noncomputable section

variable {Ω X Y : Type*} [Fintype Ω] [Fintype X] [Fintype Y]

def prob (P : Law Ω) (E : Ω → Prop) : ℝ := ∑ a,if E a then P.mass a else 0

theorem prob_nonneg (P : Law Ω) (E : Ω → Prop) : 0≤prob P E :=
  sum_nonneg (fun a _=>by split <;> first | exact P.nonneg a | exact le_rfl)

theorem prob_true (P : Law Ω) : prob P (fun _=>True)=1 := by simp [prob,P.total]

theorem prob_le_one (P : Law Ω) (E : Ω → Prop) : prob P E≤1 := by
  rw [←P.total]
  exact sum_le_sum (fun a _=>by split <;> first | exact P.nonneg a | exact le_rfl)

def condition (P : Law Ω) (E : Ω → Prop) (h : 0<prob P E) : Law Ω where
  mass a := (if E a then P.mass a else 0)/(prob P E)
  nonneg a := div_nonneg (by split <;> first | exact P.nonneg a | exact le_rfl) h.le
  total := by simp only [div_eq_mul_inv,←sum_mul]; exact mul_inv_cancel₀ h.ne'

theorem prob_push (P : Law Ω) (f : Ω → X) (x : X) : (push P f).mass x=prob P (fun a=>f a=x) :=
  push_mass ..

theorem prob_condition (P : Law Ω) (E T : Ω→Prop) (h : 0<prob P E) :
    prob (condition P E h) T = prob P (fun a=>T a ∧ E a)/prob P E := by
  simp only [prob,condition,div_eq_mul_inv,Finset.sum_mul]
  apply sum_congr rfl
  intro a _
  by_cases ht : T a <;> by_cases he : E a <;> simp [ht,he]

/-- Definition 3.2. Closeness compares the pointwise mass ratio on the common support. -/
def Close (ε : ℝ) (P Q : Law X) : Prop :=
  support P=support Q ∧ ∀x∈support P,1-ε≤P.mass x / Q.mass x ∧ P.mass x / Q.mass x≤(1-ε)⁻¹

theorem close_of_mul_bounds {ε : ℝ} (small : ε<1) (P Q : Law X)
    (pq : ∀x,(1-ε)*Q.mass x≤P.mass x) (qp : ∀x,(1-ε)*P.mass x≤Q.mass x) : Close ε P Q := by
  have ep : 0<1-ε := sub_pos.mpr small
  constructor
  · ext x
    simp only [mem_support]
    exact ⟨fun h=>(mul_pos ep h).trans_le (qp x),fun h=>(mul_pos ep h).trans_le (pq x)⟩
  · intro x hx
    have hp := (mem_support P x).mp hx
    have hq := (mul_pos ep hp).trans_le (qp x)
    refine ⟨(le_div_iff₀ hq).mpr (pq x),(div_le_iff₀ hq).mpr ?_⟩
    simpa only [div_eq_inv_mul] using (le_div_iff₀ ep).mpr ((mul_comm _ _).trans_le (qp x))

/-- Definition 3.3 for an event of positive probability. -/
def Affected (ε : ℝ) (P : Law Ω) (f : Ω → X) (E : Ω → Prop) (h : 0<prob P E) : Prop :=
  Close ε (push (condition P E h) f) (push P f)

abbrev Bit := ZMod 2

/-- Definition 3.4, for a random vector law including its factor $2^{-r}$. -/
def UniformBits {I : Type*} [Fintype I] [DecidableEq I] (ε : ℝ) (P : Law (I → Bit)) : Prop :=
  ∀s, (1-ε)/(2:ℝ)^Fintype.card I ≤ P.mass s ∧ P.mass s ≤ (1-ε)⁻¹/(2:ℝ)^Fintype.card I

/-- Definitions 3.5 and 3.6. The permitted strings lie in a single parity class. -/
def FixedParity {I : Type*} [Fintype I] [DecidableEq I] (P : Law (I → Bit)) (b : Bit) : Prop :=
  ∀s, P.mass s = if (∑i,s i)=b then 2 / (2:ℝ)^Fintype.card I else 0

def FixParityUniform {I : Type*} [Fintype I] [DecidableEq I] (ε : ℝ) (P : Law (I→Bit)) (b : Bit) : Prop :=
  ∃Q : Law (I→Bit), FixedParity Q b ∧ Close ε P Q

end
end EvenDegeneracy.Random
