import BrownErdosSos.RamseyLimits

namespace BrownErdosSos.Ramsey
open Filter
open scoped Topology
noncomputable section

/-- The strict lower extremum and ordinary upper extremum suffice separately. -/
theorem color_limit_of_bounds {r k : ℕ} (hr : 2≤r) (hk : 2≤k) {c : ℝ}
    (upper : limsup (density (2*r) r k) atTop≤c)
    (lower : c≤liminf (strictDensity (2*r) r k) atTop) :
    Tendsto (colorDensity r k) atTop (𝓝 (1/(r.factorial:ℝ)-c)) := by
  have hi := lemma4_1_limsup hr hk
  have lo := lemma4_2_liminf hr hk
  obtain ⟨a,b⟩ := bounds' hr hk
  exact tendsto_of_le_liminf_of_limsup_le (by linarith) (by linarith) b a

/-- Constants in Theorem 1.3, with the odd expression first. -/
def saving (r k : ℕ) : ℝ :=
  if Odd k then 2/(2*((2*r).choose r:ℝ)-1) else 1/((2*r).choose r:ℝ)

theorem theorem1_3_of_density_bounds {r k : ℕ} (hr : 2≤r) (hk : 2≤k)
    (upper : limsup (density (2*r) r k) atTop≤saving r k/r.factorial)
    (lower : saving r k/r.factorial≤liminf (strictDensity (2*r) r k) atTop) :
    Tendsto (colorDensity r k) atTop (𝓝 ((1/(r.factorial:ℝ))*(1-saving r k))) := by
  have eq : (1/(r.factorial:ℝ))*(1-saving r k)=1/(r.factorial:ℝ)-saving r k/r.factorial := by ring
  rw [eq]
  exact color_limit_of_bounds hr hk upper lower

end
end BrownErdosSos.Ramsey
