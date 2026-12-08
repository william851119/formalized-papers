import TightJoints.GapEnergy
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace TightJoints.GapEnergy
open Finset Filter
open scoped Topology
noncomputable section
variable {S : Type*} [Fintype S]

/-- Bounding the variance by the square of the largest adjacent gap. -/
theorem variance_bound [Nonempty S] (f : S → ℝ) (μ δ : ℝ)
    (mean : ∑ s, f s=(Fintype.card S:ℝ)*μ)
    (spread : ∀ u v, f u-f v ≤ (Fintype.card S:ℝ)*δ) :
    energy f μ ≤ (Fintype.card S:ℝ)^3*δ^2 := by
  let N : ℝ := Fintype.card S
  have hn : 0<N := Nat.cast_pos.mpr Fintype.card_pos
  have point (i : S) : (f i-μ)^2≤(N*δ)^2 := by
    have upper := sum_le_sum (s:=(univ:Finset S)) (fun j _ => spread i j)
    have lower := sum_le_sum (s:=(univ:Finset S)) (fun j _ => spread j i)
    simp only [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,mean] at upper lower
    change N*f i-N*μ≤N*(N*δ) at upper
    change N*μ-N*f i≤N*(N*δ) at lower
    rw [←mul_sub] at upper lower
    have up := (mul_le_mul_iff_right₀ hn).mp upper
    have low := (mul_le_mul_iff_right₀ hn).mp lower
    nlinarith [mul_nonneg (sub_nonneg.mpr up) (show 0≤N*δ+(f i-μ) by linarith)]
  have all := sum_le_sum (s:=univ) (fun i _ => point i)
  simpa only [sum_const,card_univ,nsmul_eq_mul,energy] using
    (all.trans_eq (by simp [N]; ring : (∑ _i:S,(N*δ)^2)=(Fintype.card S:ℝ)^3*δ^2))

/-- Iterating a fixed-factor variance decrease gives simultaneous convergence
of the coordinates, including when the starting variance vanishes. -/
theorem iterate {X : Type*} (g : X → S → ℝ) (initial : X) (μ θ : ℝ)
    (nonneg : 0≤θ) (lt : θ<1)
    (step : ∀ x, ∃ y, energy (g y) μ ≤ θ*energy (g x) μ) :
    ∃ z : ℕ → X, ∀ s, Tendsto (fun n => g (z n) s) atTop (𝓝 μ) := by
  choose next bound using step
  let z : ℕ → X := Nat.rec initial (fun _ x => next x)
  have decay (n : ℕ) : energy (g (z n)) μ ≤ θ^n*energy (g initial) μ := by
    induction n with
    | zero => simp [z]
    | succ n ih =>
      exact (bound (z n)).trans ((mul_le_mul_of_nonneg_left ih nonneg).trans_eq (by ring))
  have upper : Tendsto (fun n : ℕ => θ^n*energy (g initial) μ) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one nonneg lt).mul_const (energy (g initial) μ)
  refine ⟨z,fun s => ?_⟩
  have sqbound (n : ℕ) : (g (z n) s-μ)^2≤θ^n*energy (g initial) μ :=
    (single_le_sum (f:=fun t => (g (z n) t-μ)^2) (fun t _ => sq_nonneg _) (mem_univ s)).trans (decay n)
  have squares := squeeze_zero (fun n => sq_nonneg (g (z n) s-μ)) sqbound upper
  have absolute := Real.continuous_sqrt.continuousAt.tendsto.comp squares
  rw [Metric.tendsto_nhds]
  intro ε ep
  have h := (Metric.tendsto_nhds.mp absolute) ε ep
  simpa only [Function.comp_apply,Real.sqrt_sq_eq_abs,Real.sqrt_zero,Real.dist_eq,sub_zero,abs_abs] using h

end
end TightJoints.GapEnergy
