import Kakeya.OddAlmost
import Kakeya.Horizontal
import Kakeya.OddEnvelope

/-! Proposition 11. Complete the odd-field construction by the mean-size
translation at each dimension, and bound its first-order asymptotic error. -/

namespace Kakeya
open Polynomial
noncomputable section
variable {F : Type*} [Field F] [Fintype F]

private theorem inv_card_bounds : 0 < (Fintype.card F : ℝ)⁻¹ ∧ (Fintype.card F : ℝ)⁻¹ ≤ 1 :=
  ⟨inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos), inv_le_one_of_one_le₀ (by exact_mod_cast Fintype.card_pos)⟩

theorem oddAlmost_density (n : ℕ) (ho : Odd (Fintype.card F)) :
    (oddAlmost F n).card / (Fintype.card F : ℝ)^(n+1) =
      (almostEnvelope n).eval (Fintype.card F : ℝ)⁻¹ := by
  rw [oddAlmost_card _ ho, almostEnvelope_eval]
  have hq : (Fintype.card F : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hp : ((((Fintype.card F+1)/2 : ℕ) : ℝ)) = ((Fintype.card F:ℝ)+1)/2 := by
    apply (eq_div_iff (by norm_num)).mpr
    have he := Nat.odd_iff.mp ho
    exact_mod_cast (by omega : (Fintype.card F+1)/2 * 2 = Fintype.card F + 1)
  push_cast
  let q : ℝ := Fintype.card F
  rw [hp,pow_succ]
  change q * ((q+1)/2)^n / (q^n*q) = ((1+q⁻¹)/2)^n
  calc
    _ = ((q+1)/2)^n / q^n := by dsimp [q]; field_simp
    _ = (((q+1)/2)/q)^n := (div_pow ..).symm
    _ = _ := by congr 1; dsimp [q]; field_simp

/-- A finite-field realization under the exact recursive envelope. -/
theorem exists_odd_completion (n : ℕ) (ho : Odd (Fintype.card F)) :
    ∃ K : Finset (Fin (n+1) → F), IsKakeya (F:=F) (n:=n+1) K ∧
      (K.card : ℝ) / (Fintype.card F : ℝ)^(n+1) ≤
        (oddEnvelope n).eval (Fintype.card F:ℝ)⁻¹ := by
  classical
  let q : ℝ := Fintype.card F
  have hq : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
  have z := inv_card_bounds (F:=F)
  induction n with
  | zero =>
    refine ⟨Finset.univ, fun _ _ ↦ ⟨0, by simp⟩, ?_⟩
    simp [oddEnvelope, Fintype.card_ne_zero]
  | succ n ih =>
    obtain ⟨B, hB, hsize⟩ := ih
    let A := oddAlmost F (n+1)
    obtain ⟨u,hu⟩ := exists_translation_le A (horizontal B)
    let K := A ∪ translate (horizontal B) u
    refine ⟨K, horizontal_completion A B (oddAlmost_isAlmost _ ho) hB u, ?_⟩
    simp only [horizontal_card,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow] at hu
    let a := (almostEnvelope (n+1)).eval q⁻¹
    have ha : 0 ≤ a ∧ a ≤ 1 := almostEnvelope_bounds _ z.1.le z.2
    have hA : (A.card:ℝ) / q^(n+1+1) = a := oddAlmost_density _ ho
    have exactBound : (K.card : ℝ)/q^(n+1+1) ≤
        a + q⁻¹*((1-a)*((B.card:ℝ)/q^(n+1))) := by
      calc
        _ ≤ ((A.card:ℝ) + B.card*(1-(A.card:ℝ)/q^(n+1+1)))/q^(n+1+1) :=
          div_le_div_of_nonneg_right hu (by positivity)
        _ = _ := by rw [hA, add_div,hA,pow_succ q (n+1)]; field_simp
    apply exactBound.trans
    simp only [oddEnvelope, eval_add, eval_mul, eval_X, eval_sub, eval_one]
    exact add_le_add_right (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hsize (sub_nonneg.mpr ha.2)) z.1.le) _

theorem exists_odd_completion_floor (n : ℕ) (ho : Odd (Fintype.card F)) :
    ∃ K : Finset (Fin (n+1) → F), IsKakeya (F:=F) (n:=n+1) K ∧ K.card =
      ⌊(Fintype.card F:ℝ)^(n+1)*(oddEnvelope n).eval (Fintype.card F:ℝ)⁻¹⌋₊ := by
  classical
  obtain ⟨B, hB, hsize⟩ := exists_odd_completion n ho
  have z := inv_card_bounds (F:=F)
  have hd := oddEnvelope_bounds n z.1.le z.2
  have qpos : 0 < (Fintype.card F : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hlo := Nat.le_floor ((div_le_iff₀ (pow_pos qpos _)).mp hsize)
  rw [mul_comm] at hlo
  have hhi : ⌊(Fintype.card F:ℝ)^(n+1)*(oddEnvelope n).eval (Fintype.card F:ℝ)⁻¹⌋₊ ≤
      (Finset.univ : Finset (Fin (n+1) → F)).card := by
    simp only [Finset.card_univ,Fintype.card_fun,Fintype.card_fin]
    apply Nat.floor_le_of_le
    push_cast
    simpa using mul_le_mul_of_nonneg_left hd.2 (pow_nonneg qpos.le (n+1))
  obtain ⟨K,hsub,_,hk⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ B) hlo hhi
  refine ⟨K, fun v hv ↦ ?_, hk⟩
  obtain ⟨a,ha⟩ := hB v hv
  exact ⟨a, fun t ↦ hsub (ha t)⟩

/-- Proposition 11 in dimension n+1. The error constant is chosen before
the odd finite field. The inequality bounds the error on both sides. -/
theorem proposition_eleven (n : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (F : Type*) [Field F] [Fintype F], Odd (Fintype.card F) →
      ∃ K : Finset (Fin (n+1) → F), IsKakeya (F:=F) (n:=n+1) K ∧
        |(K.card:ℝ)/(Fintype.card F:ℝ)^(n+1) -
          (1/2:ℝ)^n*(1+((n:ℝ)+2-2*(1/2:ℝ)^n)/(Fintype.card F:ℝ))| ≤
          C/(Fintype.card F:ℝ)^2 := by
  obtain ⟨c,hc,herr⟩ := polynomial_first_order (oddEnvelope n)
  refine ⟨c+1, by positivity, fun F _ _ ho ↦ ?_⟩
  classical
  let q : ℝ := Fintype.card F
  have hq : 1 ≤ q := by
    dsimp [q]
    exact_mod_cast (show 1 ≤ Fintype.card F from Fintype.card_pos)
  have hp : 0 < q := by linarith
  obtain ⟨K,hK,hsize⟩ := exists_odd_completion_floor n ho
  refine ⟨K,hK,?_⟩
  have z := inv_card_bounds (F:=F)
  have H := herr q⁻¹ z.1.le z.2
  rw [oddEnvelope_coeff_zero,oddEnvelope_coeff_one] at H
  have ha := oddEnvelope_bounds n z.1.le z.2
  let a := (oddEnvelope n).eval q⁻¹
  change K.card = ⌊q^(n+1)*a⌋₊ at hsize
  have low : (K.card:ℝ) ≤ q^(n+1)*a := hsize ▸ Nat.floor_le (mul_nonneg (by positivity) ha.1)
  have high : q^(n+1)*a < (K.card:ℝ)+1 := hsize ▸ Nat.lt_floor_add_one _
  have E : |(K.card:ℝ)/q^(n+1)-a| ≤ 1/q^2 := by
    cases n with
    | zero =>
      have he : a=1 := by simp [a,oddEnvelope]
      simp only [he,mul_one] at hsize
      have e : (K.card:ℝ)=q := by simp [q,hsize]
      simp [he,e,hp.ne',sq_nonneg]
    | succ n =>
      have p : q^2 ≤ q^(n+1+1) := pow_le_pow_right₀ hq (by omega)
      rw [abs_le]
      constructor
      · have h : a - (K.card:ℝ)/q^(n+1+1) ≤ 1/q^(n+1+1) := by
          rw [sub_le_iff_le_add, ← add_div,le_div_iff₀ (by positivity)]
          linarith only [high]
        have h' : 1/q^(n+1+1) ≤ 1/q^2 := by gcongr
        linarith
      · have h : (K.card:ℝ)/q^(n+1+1) ≤ a := (div_le_iff₀ (by positivity)).mpr
          (by simpa only [mul_comm a] using low)
        have : 0 ≤ 1/q^2 := by positivity
        linarith
  change |(K.card:ℝ)/q^(n+1)-_| ≤ (c+1)/q^2
  let b := (1/2:ℝ)^n*(1+((n:ℝ)+2-2*(1/2:ℝ)^n)/q)
  have H' : |a-b| ≤ c/q^2 := by
    have eb : b = (1/2:ℝ)^n + ((1/2:ℝ)^n*(n+2-2*(1/2:ℝ)^n))*q⁻¹ := by dsimp [b]; ring
    rw [eb]
    simpa only [a,div_eq_mul_inv,inv_pow] using H
  calc
    _ ≤ |(K.card:ℝ)/q^(n+1)-a| + |a-b| := abs_sub_le _ _ _
    _ ≤ 1/q^2+c/q^2 := add_le_add E H'
    _ = _ := by ring

end
end Kakeya
