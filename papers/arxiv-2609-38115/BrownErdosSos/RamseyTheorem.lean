import BrownErdosSos.IntegerExponents
import BrownErdosSos.RamseyCoefficients

namespace BrownErdosSos
open Filter
open scoped Topology

/-- The generalized Ramsey coloring limit for both parities of k. -/
theorem theorem1_3 {r k : ℕ} (hr : 2≤r) (hk : 2≤k) :
    Tendsto (Ramsey.colorDensity r k) atTop (𝓝 ((1/(r.factorial:ℝ))*(1-Ramsey.saving r k))) := by
  have fit : r<2*r := by omega
  apply Ramsey.theorem1_3_of_density_bounds hr hk
  · by_cases odd : Odd k
    · simpa only [Ramsey.saving,if_pos odd,div_div,mul_comm (2*((2*r).choose r:ℝ)-1) (r.factorial:ℝ)]
        using odd_limsup hr fit hk
    · simpa only [Ramsey.saving,if_neg odd,div_div,mul_comm ((2*r).choose r:ℝ) (r.factorial:ℝ)]
        using even_limsup hr fit (by omega) hk (Nat.not_odd_iff_even.mp odd)
  · by_cases odd : Odd k
    · have large : 3≤k := by obtain ⟨j,hj⟩ := odd; omega
      simpa only [Ramsey.saving,if_pos odd,div_div,mul_comm (2*((2*r).choose r:ℝ)-1) (r.factorial:ℝ)]
        using theorem3_6 hr fit large odd
    · simpa only [Ramsey.saving,if_neg odd,div_div,mul_comm ((2*r).choose r:ℝ) (r.factorial:ℝ)]
        using Packing.equation3 hr fit hk

end BrownErdosSos
