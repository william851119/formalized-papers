import VertexMinor.FairFinite
import VertexMinor.FairEstimates
import EvenDegeneracy.Random.Failure

namespace VertexMinor
open Real Filter EvenDegeneracy.Random Fair
open scoped Classical
noncomputable section

theorem fair_failure (k n : ℕ) : prob (graphLaw (Fin n) (1/2) (by norm_num) (by norm_num))
    (fun G=>¬Universal G k) ≤ fairError k n := by
  simpa only [Fintype.card_fin,targetBound,fairError,←mul_assoc] using fair_finite (V:=Fin n) k

/-- Theorem 1.1, with the o(1) in the exponent expressed by an arbitrary positive tolerance. -/
theorem theorem1_1 {C ε : ℝ} (hc : 0<C) (he : 0<ε) : ∀ᶠ k : ℕ in atTop, ∀n : ℕ,
    (1+C)*(k:ℝ)^2/(2*logb 2 (4/3))≤n →
    1-(2:ℝ)^(-(1-ε)*C*(k:ℝ)^2/2) ≤
      prob (graphLaw (Fin n) (1/2) (by norm_num) (by norm_num)) (fun G=>Universal G k) := by
  filter_upwards [sharp_fairError hc he] with k hk
  intro n hn
  have bound := (fair_failure k n).trans (hk n hn)
  rw [prob_compl] at bound
  linarith

end
end VertexMinor
