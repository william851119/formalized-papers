import AlmostNets.SmallLevel
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Real.Sqrt

namespace AlmostNets
open Filter

/-- Uniform first-regime assertion from Theorem 2 with the level left unrestricted.
A threshold in the dimension is allowed, and the error is restricted to (0,1/4). -/
def unrestrictedFirstRegime : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ D : ℕ, ∀ (d q n : ℕ) (m ε : ℝ) (P : Finset (Point d)),
    D ≤ d → 2 ≤ d → 2 ≤ q → 0 < n → 0 < m → 0 < ε → ε < 1/4 →
    1/(2*Real.sqrt d) ≤ ε → IsAlmostNet q n m ε P →
    c * (Real.log d / ((q : ℝ)^2*ε^2*Real.log (1/ε))) ≤ m

theorem refute_unrestrictedFirstRegime : ¬ unrestrictedFirstRegime := by
  rintro ⟨c,hc,D,h⟩
  let E : ℝ := 2^2*(1/8:ℝ)^2*Real.log (1/(1/8:ℝ))
  have pos : 0 < E := by
    have hl : 0 < Real.log (1/(1/8:ℝ)) := Real.log_pos (by norm_num)
    dsimp [E]
    positivity
  have grow : Tendsto (fun d : ℕ ↦ Real.log (d : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨N,big⟩ := tendsto_atTop_atTop.mp grow (E/c+1)
  let d := max (max N D) 16
  have hd : 16 ≤ d+1 := by dsimp [d]; omega
  have hn : N ≤ d+1 := by dsimp [d]; omega
  have hD : D ≤ d+1 := by dsimp [d]; omega
  have sq : 4 ≤ Real.sqrt ((d+1:ℕ) : ℝ) := by
    apply (Real.le_sqrt (by norm_num) (by positivity)).mpr
    exact_mod_cast hd
  have hsmall : 1/(2*Real.sqrt ((d+1:ℕ) : ℝ)) ≤ (1/8:ℝ) := by
    apply (div_le_iff₀ (by linarith : 0<2*Real.sqrt ((d+1:ℕ) : ℝ))).mpr
    linarith
  have exactNet := diagonal_exact_net 2 d (by decide)
  have b := h (d+1) 2 1 1 (1/8) _ hD (by omega) (by decide) (by decide)
    (by norm_num) (by norm_num) (by norm_num) hsmall (exactNet.mono (by norm_num) (by norm_num))
  change c*(Real.log ((d+1:ℕ) : ℝ)/E) ≤ 1 at b
  rw [← mul_div_assoc,div_le_iff₀ pos,one_mul] at b
  have g := big (d+1) hn
  have lt : E/c < Real.log ((d+1:ℕ):ℝ) := by linarith
  exact (not_lt_of_ge b) (by simpa [mul_comm] using (div_lt_iff₀ hc).mp lt)

end AlmostNets
