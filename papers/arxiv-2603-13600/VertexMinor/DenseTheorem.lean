import VertexMinor.DenseTransfer
import VertexMinor.DenseSizes
import VertexMinor.MixingEvent

namespace VertexMinor
open Real Filter Finset EvenDegeneracy.Random
open scoped Classical
noncomputable section

private theorem dense_result {V : Type*} [Fintype V] [DecidableEq V] {k s : ℕ} {p : ℝ}
    (hp : 0≤p) (hq : p≤1) (h : DenseSizes (Fintype.card V) k s (min p (1-p))) :
    1-(2:ℝ)^(-(min p (1-p))^2*Fintype.card V/100) ≤ prob (graphLaw V p hp hq) (fun G=>Universal G k) := by
  let q := min p (1-p)
  let n := Fintype.card V
  have transfer := dense_transfer (graphLaw V p hp hq) h.small h.room
    ((2:ℝ)^(-q^2*(n-s:ℕ)/6)) ((2:ℝ)^(-q^2*n/40)) h.fair (fun e E=>by
      have bound := Mixing.lemma3_1_event e hp hq h.mixing E
      convert bound using 3
      dsimp [pStar,q,n]
      ring)
  have total := transfer.trans h.total
  rw [prob_compl] at total
  linarith

/-- Theorem 1.3 for every sufficiently large n and every admissible density and root count. -/
theorem theorem1_3 : ∀ᶠ n : ℕ in atTop, ∀p : ℝ, (hp : 0≤p) → (hq : p≤1) →
    100*log n/sqrt n ≤ min p (1-p) → ∀k : ℕ, (k:ℝ) ≤ min p (1-p)*sqrt n/100 →
    1-(2:ℝ)^(-(min p (1-p))^2*n/100) ≤ prob (graphLaw (Fin n) p hp hq) (fun G=>Universal G k) := by
  filter_upwards [eventually_dense_sizes] with n hn
  intro p hp hq lo k size
  have h := hn (min p (1-p)) (le_min hp (by linarith)) ((min_le_left ..).trans hq) lo k size
  have result := dense_result (V:=Fin n) hp hq (by simpa only [Fintype.card_fin] using h)
  simpa only [Fintype.card_fin] using result

end
end VertexMinor
