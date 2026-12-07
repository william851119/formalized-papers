import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

namespace AlmostNets
open Finset Matrix Unitary
noncomputable section
open scoped Classical ComplexConjugate
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem hermitian_trace_rank (A : Matrix ι ι ℂ) (h : A.IsHermitian) :
    A.trace.re^2 ≤ (A.rank : ℝ)*(A^2).trace.re := by
  classical
  let S : Finset ι := univ.filter (fun i ↦ h.eigenvalues i ≠ 0)
  have s1 : ∑ i ∈ S, h.eigenvalues i = ∑ i, h.eigenvalues i := by
    rw [Finset.sum_subset (Finset.subset_univ S)]
    intro i _ hn
    simpa [S] using hn
  have s2 : ∑ i ∈ S, (h.eigenvalues i)^2 = ∑ i, (h.eigenvalues i)^2 := by
    apply Finset.sum_subset (Finset.subset_univ S)
    intro i _ hn
    have : h.eigenvalues i=0 := by simpa [S] using hn
    simp [this]
  have card : S.card=A.rank := by simp [S,h.rank_eq_card_non_zero_eigs,Fintype.card_subtype]
  have tr : A.trace.re = ∑ i, h.eigenvalues i := by
    rw [h.trace_eq_sum_eigenvalues]
    simp
  have tr2 : (A^2).trace.re = ∑ i, (h.eigenvalues i)^2 := by
    conv_lhs => rw [h.spectral_theorem,← map_pow,conjStarAlgAut_apply,
      Matrix.trace_mul_cycle,coe_star_mul_self,one_mul]
    simp [Matrix.diagonal_pow,← Complex.ofReal_pow]
  have cs := Finset.sum_mul_sq_le_sq_mul_sq S (fun _ ↦ (1:ℝ)) h.eigenvalues
  simpa only [one_mul,one_pow,Finset.sum_const,nsmul_eq_mul,mul_one,s1,s2,card,← tr,← tr2] using cs

theorem hermitian_sq_trace (A : Matrix ι ι ℂ) (h : A.IsHermitian) :
    (A^2).trace.re = ∑ i, ∑ j, ‖A i j‖^2 := by
  simp only [pow_two,Matrix.trace,Matrix.diag,Matrix.mul_apply,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  have hc : star (A i j) = A j i := congrFun (congrFun h j) i
  rw [← hc]
  change ((A i j)*conj (A i j)).re = _
  rw [Complex.mul_conj,Complex.ofReal_re,← Complex.sq_norm,pow_two]

theorem perturbed_rank_bound (A : Matrix ι ι ℂ) (h : A.IsHermitian) (δ : ℝ)
    (diag : ∀ i, A i i=1) (off : ∀ i j, i≠j → ‖A i j‖ ≤ δ) :
    (Fintype.card ι : ℝ)^2 ≤ (A.rank : ℝ)*((Fintype.card ι : ℝ)*(1+(Fintype.card ι : ℝ)*δ^2)) := by
  have main := hermitian_trace_rank A h
  rw [hermitian_sq_trace A h] at main
  have tr : A.trace.re = (Fintype.card ι : ℝ) := by simp [Matrix.trace,Matrix.diag,diag]
  rw [tr] at main
  apply main.trans
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  calc
    _ ≤ ∑ _i : ι, (1+(Fintype.card ι : ℝ)*δ^2) := by
      apply Finset.sum_le_sum
      intro i _
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i),diag]
      simp only [norm_one,one_pow]
      have E : ∑ j ∈ univ.erase i, ‖A i j‖^2 ≤ ∑ _j ∈ univ.erase i, δ^2 := by
        apply Finset.sum_le_sum
        intro j hj
        exact pow_le_pow_left₀ (norm_nonneg _) (off i j (Finset.ne_of_mem_erase hj).symm) _
      have EE := (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset i univ)
        (fun (j : ι) _ _ ↦ sq_nonneg δ))
      have e : ∑ _j ∈ univ.erase i, δ^2 ≤ ∑ _j : ι, δ^2 := EE
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at E e
      linarith
    _ = _ := by simp [mul_add]

end
end AlmostNets
