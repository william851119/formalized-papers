import BrownErdosSos.AlterationSample
import BrownErdosSos.TransversalCount
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

namespace BrownErdosSos.Alteration
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] {N q t : ℕ}

def mapRate (c δ : ℝ) (b s t N : ℕ) := c/(δ^b*(N:ℝ)^(s-t))

theorem tuple_rate {c δ : ℝ} (hc : 0≤c) (hd : 0<δ) (one : δ≤1) (n : 0<N)
    {b s D w : ℕ} (Dw : D≤w) (possible : D≤q*b) :
    mapRate c δ b s t N^q*δ^(q*b-D)≤c^q/(δ^w*(N:ℝ)^((s-t)*q)) := by
  have nn : (0:ℝ)<N := by exact_mod_cast n
  have delta : δ^(q*b-D)*δ^D=δ^(b*q) := by
    rw [←pow_add,Nat.sub_add_cancel possible,Nat.mul_comm]
  calc _ = c^q/(δ^D*(N:ℝ)^((s-t)*q)) := by
             simp only [mapRate,div_pow,mul_pow,←pow_mul]
             field_simp
             rw [mul_assoc,delta]
       _ ≤ _ := div_le_div_of_nonneg_left (pow_nonneg hc _) (mul_pos (pow_pos hd _) (pow_pos nn _))
          (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hd.le one Dw) (pow_nonneg nn.le _))

/-- Fact 3.15. The sum of the selection probabilities is the expected
number of distinct ordered tuples satisfying the two overlap conditions. -/
theorem fact3_15 (B : Graph V) {c δ : ℝ} (hc : 0≤c) (hd : 0<δ) (one : δ≤1)
    (n : 0<N) (large : q*Fintype.card V≤N) (fit : t≤Fintype.card V) (u w : ℕ) :
    let E := univ.filter fun F : Fin q→Transversal V N=>
      Function.Injective F ∧ u≤vertexOverlap F ∧ dangerousOverlap B F≤w
    let ρ := mapRate c δ B.card (Fintype.card V) t N
    (∑F∈E,Nibble.prob univ (sampleRate B N ρ δ) (fun ω=>∀i,F i∈selected B ω)) ≤
      (((q*Fintype.card V)^(q*Fintype.card V):ℕ):ℝ)*c^q/δ^w*((N:ℝ)^(t*q)/(N:ℝ)^u) := by
  classical
  intro E ρ
  let s := Fintype.card V
  let C : ℝ := ((q*s)^(q*s):ℕ)
  have nn : (0:ℝ)<N := by exact_mod_cast n
  by_cases possible : u≤q*s
  · have each (F : Fin q→Transversal V N) (hF : F∈E) :
        Nibble.prob univ (sampleRate B N ρ δ) (fun ω=>∀i,F i∈selected B ω)≤
          c^q/(δ^w*(N:ℝ)^((s-t)*q)) := by
      obtain ⟨inj,_,Dw⟩ := (mem_filter.mp hF).2
      rw [tuple_probability B F inj]
      have used := usedMarks_add_overlap B F
      exact tuple_rate hc hd one n Dw (by omega)
    have sub : E⊆univ.filter (fun F : Fin q→Transversal V N=>u≤vertexOverlap F) :=
      fun F hF=>mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hF).2.2.1⟩
    have cnt := (card_le_card sub).trans (overlap_count u large possible)
    have realCount : (E.card:ℝ)≤(N:ℝ)^(q*s-u)*C := by dsimp only [C,s]; exact_mod_cast cnt
    have eq : (q*s-u)+u=(s-t)*q+t*q := by
      rw [Nat.sub_add_cancel possible,←Nat.add_mul,Nat.sub_add_cancel fit,Nat.mul_comm]
    have powers : (N:ℝ)^(q*s-u)*(N:ℝ)^u=(N:ℝ)^((s-t)*q)*(N:ℝ)^(t*q) := by
      rw [←pow_add,←pow_add,eq]
    apply (sum_le_sum each).trans
    simp only [sum_const,nsmul_eq_mul]
    apply (mul_le_mul_of_nonneg_right realCount
      (div_nonneg (pow_nonneg hc q) (mul_nonneg (pow_nonneg hd.le w) (pow_nonneg nn.le ((s-t)*q))))).trans
    apply le_of_eq
    change _=C*c^q/δ^w*((N:ℝ)^(t*q)/(N:ℝ)^u)
    field_simp
    linear_combination C*c^q*powers
  · have empty : E=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro F hF
      exact possible ((mem_filter.mp hF).2.2.1.trans (Nat.sub_le ..))
    rw [empty,sum_empty]
    exact mul_nonneg (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hc _)) (pow_nonneg hd.le _))
      (div_nonneg (pow_nonneg nn.le _) (pow_nonneg nn.le _))

end
end BrownErdosSos.Alteration
