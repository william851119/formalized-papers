import VertexMinor.MixingMatrix
import VertexMinor.Coefficient
import VertexMinor.MixingBounds

namespace VertexMinor.Mixing
open CliquePowers.Entropy EvenDegeneracy.Random Finset Kernel Blocks Matrix Real
open scoped Classical
noncomputable section
variable {U V : Type*} [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V] {r : ℕ}

private theorem abs_average {Ω : Type*} [Fintype Ω] (P : Law Ω) (f : Ω→ℝ) {b : ℝ}
    (hf : ∀ a,|f a|≤b) : |∑ a,P.mass a*f a|≤b := by
  calc |∑ a,P.mass a*f a| ≤ ∑ a,|P.mass a*f a| := abs_sum_le_sum_abs ..
       _ ≤ ∑ a,P.mass a*b := sum_le_sum (fun a _ => by
           rw [abs_mul,abs_of_nonneg (P.nonneg a)]
           exact mul_le_mul_of_nonneg_left (hf a) (P.nonneg a))
       _ = b := by rw [←sum_mul,P.total,one_mul]

/-- Condition on the auxiliary graph and average the Claim 3.4 bounds for
its symmetric invertible matrix, retaining the original target edges. -/
theorem final_coefficient (e : U⊕Fin r ≃ V) {p : ℝ} (hp : 0≤p) (hq : p≤1) (S : Finset (Pair U)) :
    |fourier (push (graphLaw V p hp hq) (finalBits e)) S| ≤
      4*(2:ℝ)^(-2*(pStar p)^2*((r:ℝ)*graphRank (maskGraph S)/6)) := by
  let form (z : Pair U → Bit) := character (∑ i∈S,z i)
  have identity : fourier (push (graphLaw V p hp hq) (finalBits e)) S =
      ∑ A,(graphLaw U p hp hq).mass A * ∑ B,(graphLaw (Fin r) p hp hq).mass B *
        fourier (push (iidBits p hp hq (U×Fin r)) (fun x => encode A + gramBit (pivotMatrix B) x)) S := by
    simp only [fourier,push_expect]
    change (∑ G,(graphLaw V p hp hq).mass G*form (finalBits e G))=_
    rw [Blocks.sum_graphLaw e p hp hq]
    simp only [final_assemble,form]
  rw [identity]
  apply abs_average
  intro A
  apply abs_average
  intro B
  rw [fourier_shift]
  have bound := claim3_4 hp hq (pivotMatrix B) (pivotMatrix_symm B) (pivotMatrix_unit B) S
  rw [Fintype.card_fin] at bound
  apply bound.trans
  apply coefficient_bound
  · exact le_min hp (by linarith)
  · dsimp [pStar]
    exact min_le_iff.mpr (by rcases le_total p (1/2:ℝ) with h|h; exact Or.inl h; exact Or.inr (by linarith))
  · positivity

end
end VertexMinor.Mixing
