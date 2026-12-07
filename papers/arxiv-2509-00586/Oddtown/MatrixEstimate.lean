import Oddtown.BinaryCount
import Oddtown.Cover
import Oddtown.DecayConstants
import Oddtown.IncidenceNormalization

namespace Oddtown
open Finset Matrix Module Submodule
open scoped Classical
noncomputable section
variable {I J K : Type*} [Fintype I] [Fintype J] [Fintype K] {p : ℕ} [Fact p.Prime]

/-- Apply the pointwise Fourier estimate to the selected columns and
count binary outputs. This is the last step of Lemma 3.5. -/
theorem probability_from_atoms (L : Matrix I J (ZMod p)) (distinct : Function.Injective L.col)
    (odd : 3≤p) (lower : 36*log₂ p≤Fintype.card I)
    (upper : (Fintype.card I:ℝ)≤3*log₂ (Fintype.card J))
    (atoms : ∀ T : Finset J, let S := L.submatrix id (fun t : T => t.val)
       Admissible S ((Fintype.card I:ℝ)/36) → ∀ x, binaryMass S x≤1/(p:ℝ)^T.card +
         Real.exp (-(Real.pi^2)*((Fintype.card I:ℝ)/36)/(2*(p:ℝ)^2))) :
    ((binarySupports L).card:ℝ)/(2:ℝ)^Fintype.card I≤
      3*(2:ℝ)^(-(Fintype.card I:ℝ)/(36*(p:ℝ)^2)) := by
  obtain ⟨T,sz,good⟩ := admissible_selection L distinct odd lower upper
  have raw := count_binary_output _ (by positivity) (atoms T good)
  rw [Fintype.card_coe] at raw
  exact (div_le_div_of_nonneg_right (Nat.cast_le.mpr (binary_probability_restrict L T)) (by positivity)).trans
    (raw.trans (decay_constants (Nat.cast_nonneg _) odd sz))

/-- A normalized basis injects the input rows into the successful
binary supports of the probability experiment. -/
theorem rank_from_normalization (L : Matrix I J (ZMod p)) {k : ℕ}
    (fk : k≤(binarySupports L).card)
    (prob : ((binarySupports L).card:ℝ)/(2:ℝ)^Fintype.card I≤
      3*(2:ℝ)^(-(Fintype.card I:ℝ)/(36*(p:ℝ)^2))) :
    (1+1/(36*(p:ℝ)^2))*(log₂ k-2)≤Fintype.card I := by
  apply rank_from_binary_support_bound (Fact.out : p.Prime).pos
  exact (Nat.cast_le.mpr fk).trans (by simpa only [mul_comm] using (div_le_iff₀ (by positivity)).mp prob)

end
end Oddtown
