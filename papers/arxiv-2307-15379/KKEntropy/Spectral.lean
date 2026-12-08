import KKEntropy.SpectralScalar
import KKEntropy.TriangleTrace
import Mathlib.Analysis.Matrix.Spectrum

namespace KKEntropy.WeightedGraph
open Finset Matrix Unitary
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem trace_powers (M : Matrix V V ℝ) (hm : M.IsHermitian) (k : ℕ) :
    (M^k).trace=∑ i, hm.eigenvalues i^k := by
  conv_lhs => rw [hm.spectral_theorem,←map_pow,conjStarAlgAut_apply,
    Matrix.trace_mul_cycle,coe_star_mul_self,one_mul]
  simp [Matrix.diagonal_pow]

theorem spectral_trace_bound (M : Matrix V V ℝ) (hm : M.IsHermitian) :
    ((M^3).trace)^2≤((M^2).trace)^3 := by
  rw [trace_powers M hm 3,trace_powers M hm 2]
  exact cube_sum_sq_le_square_sum_cube _ _

/-- The direct spectral proof of Theorem 5.5 for d=3. -/
theorem theorem5_5_spectral (w : Finset V → ℕ) :
    (∑ S∈(univ : Finset V).powersetCard 3,∏ v∈S,(w (S.erase v):ℝ)^(1/(2:ℝ))) ≤
      Real.sqrt 2/3*(∑ S∈(univ : Finset V).powersetCard 2,(w S:ℝ))^(3/(2:ℝ)) := by
  let M := rootMatrix w
  have sym : M.IsHermitian := by
    ext i j
    change star (M j i)=M i j
    simpa only [star_trivial] using symmetric w j i
  have bound := spectral_trace_bound M sym
  dsimp only [M] at bound
  rw [trace_cube,trace_square] at bound
  let N := ∑ S∈(univ : Finset V).powersetCard 2,(w S:ℝ)
  have pos : 0≤N := sum_nonneg fun _ _ => Nat.cast_nonneg _
  have power : (N^(3/(2:ℝ)))^2=N^3 := by
    rw [←Real.rpow_natCast (N^(3/(2:ℝ))) 2,←Real.rpow_mul pos]
    norm_num
  have rhs : (Real.sqrt 2/3*N^(3/(2:ℝ)))^2=2/9*N^3 := by
    rw [mul_pow,div_pow,Real.sq_sqrt (by norm_num),power]
    norm_num
  simp_rw [←Real.sqrt_eq_rpow]
  change _ ≤ Real.sqrt 2/3*N^(3/(2:ℝ))
  apply le_of_pow_le_pow_left₀ (n:=2) (by decide) (by positivity)
  rw [rhs]
  change (6*_ )^2≤(2*N)^3 at bound
  nlinarith only [bound]

end
end KKEntropy.WeightedGraph
