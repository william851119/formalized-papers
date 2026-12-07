import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith

namespace Oddtown
open Real Set

/-- The Gaussian bound on a Bernoulli cosine used in Proposition 3.6. -/
theorem abs_cos_bound {t : ℝ} (ht : |t|≤π/2) : |cos t| ≤ exp (-(t^2)/2) := by
  have pos := Real.pi_pos
  have at0 : (0:ℝ)∈Icc 0 (π/2) := ⟨le_rfl,by linarith⟩
  have aux (x : ℝ) (h : x∈Icc 0 (π/2)) : x*cos x ≤ sin x := by
    have der (u : ℝ) : HasDerivAt (fun z => sin z-z*cos z) (u*sin u) u := by
      convert! (hasDerivAt_sin u).sub ((hasDerivAt_id u).mul (hasDerivAt_cos u)) using 1
      simp only [id_eq]
      ring
    have mono : MonotoneOn (fun z => sin z-z*cos z) (Icc 0 (π/2)) := by
      apply monotoneOn_of_hasDerivWithinAt_nonneg (f':=fun u => u*sin u) (convex_Icc ..)
      · exact fun u _ => (der u).continuousAt.continuousWithinAt
      · exact fun u _ => (der u).hasDerivWithinAt
      · intro u hu
        have lim := interior_subset hu
        exact mul_nonneg lim.1 (sin_nonneg_of_nonneg_of_le_pi lim.1 (by linarith [lim.2]))
    have diff := mono at0 h h.1
    simp at diff
    linarith
  have der (u : ℝ) : HasDerivAt (fun z => cos z * exp (z^2/2))
      ((u*cos u-sin u)*exp (u^2/2)) u := by
    convert! (hasDerivAt_cos u).mul (((hasDerivAt_id u).pow 2).div_const 2).exp using 1
    simp only [Pi.pow_apply,id_eq]
    ring
  have anti : AntitoneOn (fun z => cos z * exp (z^2/2)) (Icc 0 (π/2)) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (f':=fun u => (u*cos u-sin u)*exp (u^2/2)) (convex_Icc ..)
    · exact fun u _ => (der u).continuousAt.continuousWithinAt
    · exact fun u _ => (der u).hasDerivWithinAt
    · exact fun u hu => mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (aux u (interior_subset hu))) (exp_pos _).le
  have bound := anti at0 ⟨abs_nonneg t,ht⟩ (abs_nonneg t)
  dsimp only at bound
  rw [Real.cos_abs,sq_abs] at bound
  have cospos : 0≤cos t := cos_nonneg_of_mem_Icc ⟨by linarith [(abs_le.mp ht).1],(abs_le.mp ht).2⟩
  rw [abs_of_nonneg cospos,neg_div,exp_neg,←one_div,le_div_iff₀ (exp_pos _)]
  simpa using bound

end Oddtown
