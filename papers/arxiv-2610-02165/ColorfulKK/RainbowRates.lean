import ColorfulKK.RainbowRatios

namespace ColorfulKK
open Real

/-- The deficit for rainbow six-cliques in the Cayley construction is of order 1/r. -/
theorem cayley_six_rate {r : ℝ} (hr : 15≤r) :
    1/r ≤ 1-cayleySixRatio r ∧ 1-cayleySixRatio r ≤ 27/r := by
  have pos : 0<r := by linarith
  have step := sub_nonneg.mpr hr
  let x := r-15
  have hx : 0≤x := step
  have eq : r=x+15 := by dsimp [x]; ring
  unfold cayleySixRatio
  constructor <;>
    field_simp [pos,show 0<r+1 by linarith] <;>
    rw [eq] <;> apply sub_nonneg.mp <;> ring_nf <;> positivity

/-- In the rainbow complete graph r=n(n-1)/2. Its normalized six-clique
deficit is of order 1/√r. -/
theorem complete_six_rate {n r : ℝ} (hn : 6≤n) (palette : r=n*(n-1)/2) :
    1/sqrt r ≤ 1-completeSixRatio n ∧ 1-completeSixRatio n ≤ 14/sqrt r := by
  let x := n-6
  have hx : 0≤x := sub_nonneg.mpr hn
  have eq : n=x+6 := by dsimp [x]; ring
  have np : 0<n := by linarith
  have n1 : 0<n-1 := by linarith
  have rp : 0<r := by rw [palette]; positivity
  have lo : n/2 ≤ sqrt r := by
    apply le_sqrt_of_sq_le
    rw [palette]; nlinarith [mul_nonneg np.le (show 0≤n-2 by linarith)]
  have hi : sqrt r ≤ n := by
    apply (sqrt_le_iff.mpr ⟨np.le,?_⟩)
    rw [palette]; nlinarith [sq_nonneg n]
  have low : 1/sqrt r ≤ 2/n := (div_le_div_iff₀ (sqrt_pos.mpr rp) np).mpr (by linarith)
  have high : 14/n ≤ 14/sqrt r := div_le_div_of_nonneg_left (by norm_num) (sqrt_pos.mpr rp) hi
  refine ⟨low.trans ?_,le_trans ?_ high⟩ <;> unfold completeSixRatio <;>
    field_simp [np,n1] <;> rw [eq] <;> apply sub_nonneg.mp <;> ring_nf <;> positivity

/-- Comparison of the three normalized K₄ formulas in Section 7.4 at a common palette size. -/
theorem four_ratio_comparison {r : ℝ} (hr : 4≤r) :
    (r-4)^2/(r*(r-1)) ≤ cayleyFourRatio r ∧
    (r-3)*(r-5)/(r*(r-1)) ≤ cayleyFourRatio r := by
  let x := r-4
  have hx : 0≤x := sub_nonneg.mpr hr
  have eq : r=x+4 := by dsimp [x]; ring
  have pos : 0<r := by linarith
  have p : 0<r-1 := by linarith
  have q : 0<r+1 := by linarith
  unfold cayleyFourRatio
  constructor <;> apply (div_le_div_iff₀ (mul_pos pos p) (mul_pos pos q)).mpr <;>
    rw [eq] <;> apply sub_nonneg.mp <;> ring_nf <;> positivity

end ColorfulKK
