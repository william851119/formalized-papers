import EvenDegeneracy.Random.Bits
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace VertexMinor
open Finset CliquePowers.Entropy EvenDegeneracy.Random
open scoped Classical
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]

def fourier (P : Law (I→Bit)) (S : Finset I) : ℝ :=
  ∑ x,P.mass x*character (∑i∈S,x i)

def tvUniform (P : Law (I→Bit)) : ℝ :=
  (∑ x, |P.mass x-1/(2:ℝ)^Fintype.card I|)/2

private theorem sign_abs (a : Bit) : |character a|=1 := by
  rcases bit_cases a with rfl|rfl <;> norm_num [character]

private theorem inversion_kernel (x y : I→Bit) :
    (∑ S : Finset I, character (∑i∈S,x i)*character (∑i∈S,y i)) =
      if x=y then (2:ℝ)^Fintype.card I else 0 := by
  have eq := prod_one_add (f:=fun i=>character (x i)*character (y i)) (univ : Finset I)
  have p (i : I) : 1+character (x i)*character (y i) = if x i=y i then 2 else 0 := by
    have h := character_indicator (x i) (y i)
    by_cases ha : x i=y i <;> simp only [ha,if_true,if_false] at h ⊢ <;> linarith
  simp only [powerset_univ,prod_mul_distrib,←character_sum,p] at eq
  rw [←eq]
  by_cases h : x=y
  · subst y; simp
  · obtain ⟨i,hi⟩ : ∃i,x i≠y i := Function.ne_iff.mp h
    rw [if_neg h,prod_eq_zero (mem_univ i) (if_neg hi)]

/-- Fourier inversion, with the normalization used in Claim 3.3. -/
theorem fourier_inversion (P : Law (I→Bit)) (x : I→Bit) :
    ∑ S : Finset I, character (∑i∈S,x i)*fourier P S =
      (2:ℝ)^Fintype.card I * P.mass x := by
  simp only [fourier,mul_sum]
  rw [sum_comm]
  calc
    _ = ∑ y, P.mass y * ∑ S : Finset I, character (∑i∈S,x i)*character (∑i∈S,y i) := by
      apply sum_congr rfl
      intro y _
      rw [mul_sum]
      apply sum_congr rfl
      intro _ _
      ring
    _ = _ := by simp [inversion_kernel,mul_ite,mul_comm]

/-- Claim 3.3, the triangle inequality after deletion of the constant character. -/
theorem claim3_3 (P : Law (I→Bit)) :
    tvUniform P ≤ (∑ S∈(univ : Finset (Finset I)).erase ∅, |fourier P S|)/2 := by
  let N := (2:ℝ)^Fintype.card I
  let C := ∑ S∈(univ : Finset (Finset I)).erase ∅, |fourier P S|
  have pos : 0<N := by dsimp [N]; positivity
  have point (x : I→Bit) : |P.mass x - 1/N|≤C/N := by
    have e := sum_erase_add (univ : Finset (Finset I))
      (fun S=>character (∑i∈S,x i)*fourier P S) (mem_univ ∅)
    rw [fourier_inversion] at e
    simp only [sum_empty,show character 0=1 from rfl,one_mul] at e
    have unit : fourier P ∅=1 := by simp [fourier,character,P.total]
    have residual : N*P.mass x-1=∑S∈(univ : Finset (Finset I)).erase ∅,
        character (∑i∈S,x i)*fourier P S := by
      rw [unit] at e
      dsimp [N]
      linarith
    have a : |N*P.mass x-1|≤C := by
      rw [residual]
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      simp [C,abs_mul,sign_abs]
    rw [←div_le_div_iff_of_pos_right pos] at a
    calc
      _ = |(N*P.mass x-1)/N| := by congr 1; field_simp
      _ = _ := by rw [abs_div,abs_of_pos pos]
      _ ≤ _ := a
  have cards : (Fintype.card (I→Bit):ℝ)=N := by
    simp [Bit,ZMod.card,N]
  unfold tvUniform
  apply div_le_div_of_nonneg_right _ (by norm_num)
  calc
    _ ≤ ∑_ : I→Bit, C/N := sum_le_sum (fun x _=>point x)
    _ = C := by rw [sum_const,card_univ,nsmul_eq_mul,cards]; field_simp
end
end VertexMinor
