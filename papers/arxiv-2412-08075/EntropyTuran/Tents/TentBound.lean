import EntropyTuran.Tents.Superadditive
import EntropyTuran.SpectralRadius
import Mathlib.Algebra.BigOperators.Intervals

namespace EntropyTuran.Tents
open CliquePowers CliquePowers.Entropy Finset Real
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ} {G : Finset (Finset V)}

theorem faceEntropy_full (P : Law (Ordered G k)) (symm : Spectral.Symmetric P) :
    faceEntropy P k = nats P := by
  have eq := onPositions_entropy P symm (univ : Finset (Fin k))
  simp only [card_univ,Fintype.card_fin] at eq
  rw [←eq]
  apply nats_push_inj
  intro x y h
  exact Ordered.tuple_distinguishes (funext (fun j => congrFun h ⟨j,mem_univ _⟩))

/-- The introduction to Section 7 identifies the product of the ratio
sequence with the entropic blowup density of the edge law. -/
theorem ratio_product (P : Law (Ordered G k)) (symm : Spectral.Symmetric P) (j : Fin k) :
    (∏ i ∈ range k, ratio P (i+1)) = exp (Spectral.logScore 1 j P) := by
  simp only [ratio,←exp_sum,Spectral.logScore,div_one,marginal_entropy P symm j]
  apply congrArg exp
  rw [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul]
  congr 1
  have h := sum_range_reflect (fun i => increment P (i+1)) k
  calc
    _ = ∑ i ∈ range k, increment P ((k-1-i)+1) := by
      apply sum_congr rfl
      intro i hi
      have := mem_range.mp hi
      congr 1
      omega
    _ = ∑ i ∈ range k, increment P (i+1) := h
    _ = nats P := by
      simp only [increment, Nat.add_sub_cancel, sum_range_sub,faceEntropy_full P symm,faceEntropy_zero,sub_zero]

/-- Theorem 7.1, first proof from Lemmas 7.2 and 7.3. -/
theorem theorem7_1 (P : Law (Ordered G k)) (symm : Spectral.Symmetric P) (dst : Uniform G k)
    (free : TwoTentFree G k) (j : Fin k) :
    exp (Spectral.logScore 1 j P) ≤ (k.factorial : ℝ) / (k : ℝ)^k := by
  rw [←ratio_product P symm j]
  exact product_of_superadditive (Nat.zero_lt_of_lt j.isLt) (ratio P) (ratio_last P)
    (fun i _ _ => (ratio_positive P i).le) (lemma7_2 P symm dst free)

theorem theorem7_1_bits (P : Law (Ordered G k)) (symm : Spectral.Symmetric P) (dst : Uniform G k)
    (free : TwoTentFree G k) (j : Fin k) :
    bits P - (k:ℝ)*bits (Spectral.marginal j P) ≤ log ((k.factorial : ℝ)/(k:ℝ)^k)/log 2 := by
  have lo := theorem7_1 P symm dst free j
  have b := log_le_log (exp_pos _) lo
  rw [log_exp] at b
  simp only [Spectral.logScore, div_one] at b
  rw [bits,bits, ←mul_div_assoc, ←sub_div]
  exact div_le_div_of_nonneg_right b (log_pos (by norm_num : (1:ℝ)<2)).le

theorem twoTent_radius (dst : Uniform G k) (free : TwoTentFree G k) (j : Fin k) :
    Spectral.radius G k 1 ≤ (k.factorial : ℝ)/(k:ℝ)^k := by
  rw [←Spectral.proposition5_4 G (by norm_num : (0:ℝ)<1) j]
  apply csSup_le ⟨0,Set.mem_insert _ _⟩
  rintro x (rfl|⟨P,h,rfl⟩)
  · positivity
  · exact theorem7_1 P h dst free j

end
end EntropyTuran.Tents
