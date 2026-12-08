import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace EntropyTuran.Tents
open Finset Real
open scoped symmDiff BigOperators
noncomputable section

/-- The closed neighborhood in the auxiliary graph from the proof of Theorem 1.8. -/
def intersectionBall (k : ℕ) (α : ℝ) (A : Finset (Fin (2*k))) : Finset (Finset (Fin (2*k))) :=
  ((univ : Finset (Fin (2*k))).powersetCard k).filter (fun B => α*k ≤ (A ∩ B).card)

theorem mem_intersectionBall {k : ℕ} {α : ℝ} {A B : Finset (Fin (2*k))} :
    B ∈ intersectionBall k α A ↔ B.card=k ∧ α*k ≤ (A ∩ B).card := by
  simp [intersectionBall, mem_powersetCard]

private theorem distance_le {k : ℕ} {α : ℝ} {A B : Finset (Fin (2*k))}
    (ha : A.card=k) (hb : B ∈ intersectionBall k α A) :
    ((A ∆ B).card : ℝ) ≤ 2*k*(1-α) := by
  obtain ⟨size,shared⟩ := mem_intersectionBall.mp hb
  have le : (A ∆ B).card ≤ (A\B).card+(B\A).card := by
    rw [Finset.symmDiff_def]
    exact card_union_le _ _
  have left := card_sdiff_add_card_inter A B
  have right := card_sdiff_add_card_inter B A
  rw [inter_comm B A,size] at right
  rw [ha] at left
  have bound : (A ∆ B).card + 2*(A∩B).card ≤ 2*k := by omega
  have realBound : ((A ∆ B).card:ℝ)+2*((A∩B).card:ℝ) ≤ 2*(k:ℝ) := by exact_mod_cast bound
  nlinarith only [realBound,shared]

/-- The binary-entropy estimate for the auxiliary degree, including the
center itself. Weighting each subset by q to the power of its symmetric
difference gives the binomial estimate without an asymptotic error. -/
theorem intersectionBall_card_le {k : ℕ} {α : ℝ} (half : 1/2 < α) (lt : α < 1)
    (A : Finset (Fin (2*k))) (size : A.card=k) :
    ((intersectionBall k α A).card : ℝ) ≤ exp (2*binEntropy α)^k := by
  let q : ℝ := (1-α)/α
  have ap : 0 < α := by linarith
  have qp : 0 < q := div_pos (sub_pos.mpr lt) ap
  have qle : q ≤ 1 := (div_le_one ap).mpr (by linarith)
  let c := exp (-(2*(k:ℝ)*(1-α))*log q)
  have unit (B) (hb : B ∈ intersectionBall k α A) : 1 ≤ c * q^(A ∆ B).card := by
    have cmp := mul_le_mul_of_nonpos_right (distance_le size hb) (log_nonpos qp.le qle)
    have mass : q^(A ∆ B).card = exp (((A ∆ B).card:ℝ)*log q) := by
      rw [Real.exp_nat_mul,Real.exp_log qp]
    rw [mass,← Real.exp_add]
    apply Real.one_le_exp_iff.mpr
    linarith
  let flip : Finset (Fin (2*k)) ≃ Finset (Fin (2*k)) :=
    ⟨fun B => A ∆ B,fun B => A ∆ B,symmDiff_symmDiff_cancel_left A,symmDiff_symmDiff_cancel_left A⟩
  have total : (∑ B : Finset (Fin (2*k)), q^(A ∆ B).card) = (q+1)^(2*k) := by
    calc
      _ = ∑ S : Finset (Fin (2*k)), q^S.card := flip.sum_comp (fun S => q^S.card)
      _ = _ := by simpa using Fintype.sum_pow_mul_eq_add_pow (Fin (2*k)) q 1
  calc
    _ = ∑ _B ∈ intersectionBall k α A, (1:ℝ) := by simp
    _ ≤ ∑ B ∈ intersectionBall k α A, c*q^(A ∆ B).card := sum_le_sum unit
    _ ≤ ∑ B : Finset (Fin (2*k)), c*q^(A ∆ B).card :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => mul_nonneg (exp_pos _).le (pow_nonneg qp.le _))
    _ = c*(q+1)^(2*k) := by rw [← mul_sum,total]
    _ = _ := by
      have norm : q+1 = α⁻¹ := by dsimp [q]; field_simp; ring
      have logq : log q = log (1-α)-log α := log_div (sub_pos.mpr lt).ne' ap.ne'
      rw [norm, ← Real.exp_log (inv_pos.mpr ap), ← Real.exp_nat_mul, ← Real.exp_add,
        ← Real.exp_nat_mul, Real.log_inv,logq]
      apply congrArg exp
      simp only [binEntropy,log_inv,Nat.cast_mul,Nat.cast_ofNat]
      ring

end
end EntropyTuran.Tents
