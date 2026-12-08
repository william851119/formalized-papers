import VertexMinor.RectangularFrequencies
import VertexMinor.MixingTheorem

namespace VertexMinor.Bipartite
open Matrix Finset EvenDegeneracy.Random CliquePowers.Entropy Mixing
open scoped Classical
noncomputable section
variable {I J T : Type*} [Fintype I] [Fintype J] [Fintype T] [DecidableEq I] [DecidableEq J] [DecidableEq T]

theorem rect_coefficient {p : ℝ} (hp : 0≤p) (hq : p≤1) (M : Matrix T T Bit) (unit : IsUnit M)
    (D : I×J→Bit) (S : Finset (I×J)) :
    |fourier (push (iidBits p hp hq ((I⊕J)×T)) (fun X=>D+rectBit M X)) S| ≤
      4*(2:ℝ)^(-2*(pStar p)^2*((Fintype.card T:ℝ)*frequencyRank S/6)) := by
  obtain ⟨A,pol,rank⟩ := rect_rank unit S
  rw [fourier_shift,fourier,push_expect]
  apply (lemma2_1 hp hq _ A pol).trans
  rw [rank,mul_comm (graphRank _)]
  apply (rank_floor_decay hp hq _).trans
  push_cast
  have half : pStar p≤1/2 := by
    dsimp [pStar]
    rcases le_total p (1-p) with h|h <;> simp [h] <;> linarith
  exact coefficient_bound (q:=pStar p) (le_min hp (by linarith)) half (by positivity)

/-- Mixing on the full target rectangle, after fixing its original entries
and the ordered auxiliary block. The row and column classes need not be equal. -/
theorem rectangular_mix {p : ℝ} (hp : 0≤p) (hq : p≤1) (M : Matrix T T Bit) (unit : IsUnit M)
    (D : I×J→Bit) (small : (Fintype.card I + Fintype.card J : ℝ) ≤ (pStar p)^2*Fintype.card T/6) :
    tvUniform (push (iidBits p hp hq ((I⊕J)×T)) (fun X=>D+rectBit M X)) ≤
      (2:ℝ)^(-((pStar p)^2*Fintype.card T/6)) := by
  let P := push (iidBits p hp hq ((I⊕J)×T)) (fun X=>D+rectBit M X)
  let b (a : ℕ) := 4*(2:ℝ)^(-2*(pStar p)^2*((Fintype.card T:ℝ)*a/6))
  have coeff := rect_frequency_sum (fun S=>|fourier P S|) b (fun a=>by dsimp [b]; positivity)
    (fun S _=>rect_coefficient hp hq M unit D S)
  apply (claim3_3 P).trans
  apply (div_le_div_of_nonneg_right coeff (by norm_num : (0:ℝ)≤2)).trans
  apply weighted_rank_bound
  simpa using small
end
end VertexMinor.Bipartite
