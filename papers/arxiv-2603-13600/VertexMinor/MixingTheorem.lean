import VertexMinor.ExactRank
import VertexMinor.MixingFourier
import VertexMinor.RankFrequencies

namespace VertexMinor.Mixing
open CliquePowers.Entropy EvenDegeneracy.Random Finset Real
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {s r : ℕ}

/-- Grouping positive-rank graph frequencies completes both the ordinary and
the rectangular mixing estimates. -/
theorem weighted_rank_bound {q : ℝ} (small : (s:ℝ)≤q^2*r/6) :
    (∑ i∈range s,(rankCount s (i+1):ℝ)*(4*(2:ℝ)^(-2*q^2*((r:ℝ)*(i+1:ℕ)/6))))/2 ≤
      (2:ℝ)^(-(q^2*r/6)) := by
  let b (a : ℕ) := 4*(2:ℝ)^(-2*q^2*((r:ℝ)*a/6))
  have term (i : ℕ) : (rankCount s (i+1):ℝ)*b (i+1) ≤ (2:ℝ)^(((s:ℝ)-2*q^2*r/6)*((i:ℝ)+1)) := by
    have bound := theorem2_2 (s:=s) (a:=i+1) (by omega)
    calc (rankCount s (i+1):ℝ)*b (i+1) ≤ (2:ℝ)^((s:ℝ)*(i+1:ℕ)-2)*b (i+1) :=
           mul_le_mul_of_nonneg_right bound (by dsimp [b]; positivity)
         _ = _ := by
           dsimp only [b]
           rw [show (4:ℝ)=(2:ℝ)^(2:ℝ) from by norm_num,←Real.rpow_add (by norm_num : (0:ℝ)<2),
             ←Real.rpow_add (by norm_num : (0:ℝ)<2)]
           congr 1
           push_cast
           ring
  apply (div_le_div_of_nonneg_right (sum_le_sum (fun i (_ : i∈range s) => term i)) (by norm_num : (0:ℝ)≤2)).trans
  cases s with
  | zero => simp; positivity
  | succ n => exact rank_sum (by omega) small

/-- Lemma 3.1. The equivalence labels the target vertices and lists the
auxiliary vertices in the specified pivot order. -/
theorem lemma3_1 (e : Fin s⊕Fin r ≃ V) {p : ℝ} (hp : 0≤p) (hq : p≤1)
    (small : (s:ℝ)≤(pStar p)^2*r/6) :
    tvUniform (push (graphLaw V p hp hq) (finalBits e)) ≤ (2:ℝ)^(-((pStar p)^2*r/6)) := by
  let P := push (graphLaw V p hp hq) (finalBits e)
  let q := pStar p
  let b (a : ℕ) := 4*(2:ℝ)^(-2*q^2*((r:ℝ)*a/6))
  have coeff := frequency_sum (s:=s) (fun S => |fourier P S|) b (fun a => by dsimp [b]; positivity)
    (fun S _ => final_coefficient e hp hq S)
  apply (claim3_3 P).trans
  apply (div_le_div_of_nonneg_right coeff (by norm_num : (0:ℝ)≤2)).trans
  exact weighted_rank_bound small

end
end VertexMinor.Mixing
