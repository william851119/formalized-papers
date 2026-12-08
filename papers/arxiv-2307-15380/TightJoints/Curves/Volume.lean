import TightJoints.Curves.Count
import TightJoints.Curves.Normalized
import KKEntropy.Joints.LatticeVolume

namespace TightJoints.Curves.Configuration
open KKEntropy.Joints Finset Kakeya MeasureTheory Metric Filter
open scoped Topology Classical
noncomputable section
variable {K P L : Type*} [Field K] [Fintype P] [Nonempty P] {d : ℕ}
    (C : TightJoints.Curves.Configuration K P L d)

private theorem choose_lower {n : ℕ} (hn : 0<n) (d : ℕ) :
    1/(d.factorial:ℝ) ≤ ((n+d).choose d:ℝ)*(1/(n:ℝ))^d := by
  have nat : n^d ≤ d.factorial*(n+d).choose d := calc
    _ ≤ (n+1)^d := Nat.pow_le_pow_left (Nat.le_succ _) _
    _ ≤ (n+1).ascFactorial d := Nat.pow_succ_le_ascFactorial _ _
    _ = _ := Nat.ascFactorial_eq_factorial_mul_choose _ _
  rw [one_div_pow,mul_one_div,div_le_div_iff₀ (by positivity) (by positivity)]
  simpa only [one_mul,mul_one,mul_comm] using (show (n:ℝ)^d≤(d.factorial:ℝ)*( (n+d).choose d:ℝ) by
    exact_mod_cast nat)

/-- Corollary 5.5. Counting all degree-n polynomials gives a lower bound on
the sum of the actual polytope volumes. Only the upper lattice comparison
from Lemma 5.4 is needed. -/
theorem corollary5_5 (z : P → ℝ) (positive : ∀ p, 0<z p) :
    1/(d.factorial:ℝ) ≤ ∑ p, polyVolume (C.beta z p) 1 := by
  classical
  let E (p : P) := S (C.beta z p) 1
  have finite_bound (n : ℕ) (hn : 0<n) :
      1/(d.factorial:ℝ) ≤ ∑ p, volume.real (cthickening (1/(n:ℝ)) (E p)) := calc
    _ ≤ ((n+d).choose d:ℝ)*(1/(n:ℝ))^d := choose_lower hn _
    _ ≤ (∑ p, ((C.tests n z p).card:ℝ))*(1/(n:ℝ))^d := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact_mod_cast C.corollary5_3 n z positive
    _ = ∑ p, ((C.tests n z p).card:ℝ)*(1/(n:ℝ))^d := Finset.sum_mul ..
    _ ≤ _ := sum_le_sum fun p _ => count_grid_le hn _ (isCompact_S ..)
      (fun a ha => C.normalized_mem hn z positive p ha)
  have limit : Tendsto (fun n : ℕ => ∑ p, volume.real (cthickening (1/(n:ℝ)) (E p)))
      atTop (𝓝 (∑ p, volume.real (E p))) :=
    tendsto_finsetSum _ fun p _ => tendsto_grid_volume (isCompact_S ..)
  exact ge_of_tendsto limit (eventually_atTop.2 ⟨1,fun n hn => finite_bound n hn⟩)

end
end TightJoints.Curves.Configuration
