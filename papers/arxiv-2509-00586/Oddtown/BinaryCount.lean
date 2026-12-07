import Oddtown.Normalize

namespace Oddtown
open Matrix Finset
open scoped Classical
noncomputable section
variable {I J : Type*} [Fintype I] [Fintype J] {p : ℕ} [Fact p.Prime]

/-- Bounding each atom by B bounds the mass of binary output vectors
by 2 to the power of the output dimension times B. -/
theorem count_binary_output (L : Matrix I J (ZMod p)) {B : ℝ} (pos : 0≤B)
    (atom : ∀ x, binaryMass L x≤B) :
    ((binarySupports L).card:ℝ)/(2:ℝ)^Fintype.card I ≤ (2:ℝ)^Fintype.card J*B := by
  classical
  let S := binarySupports L
  let V := S.image (rowSum L)
  let encode (x : J→ZMod p) : Finset J := univ.filter (x · =1)
  have binary {x} (h : x∈V) (j : J) : x j=0 ∨ x j=1 := by
    obtain ⟨s,hs,rfl⟩ := mem_image.mp h
    exact (mem_filter.mp hs).2 j
  have cards : V.card≤2^Fintype.card J := by
    rw [←Fintype.card_finset,←card_univ]
    apply card_le_card_of_injOn encode (fun _ _ => mem_univ _)
    intro x hx y hy eq
    funext j
    have e : j∈encode x ↔ j∈encode y := by rw [eq]
    simp only [encode,mem_filter,mem_univ,true_and] at e
    rcases binary hx j with h|h <;> rcases binary hy j with h'|h' <;> simp_all
  have fiber (x : J→ZMod p) : ((S.filter (fun U => rowSum L U=x)).card:ℝ) ≤
      B*(2:ℝ)^Fintype.card I := by
    have sub : (S.filter (fun U => rowSum L U=x)).card≤
        (univ.filter (fun U => rowSum L U=x)).card :=
      card_le_card (filter_subset_filter _ (subset_univ S))
    exact (Nat.cast_le.mpr sub).trans ((div_le_iff₀ (by positivity)).mp (atom x))
  have split := card_eq_sum_card_image (rowSum L) S
  apply (div_le_iff₀ (by positivity)).mpr
  change (S.card:ℝ)≤_
  calc
    (S.card:ℝ) = ∑ x∈V, ((S.filter (fun U => rowSum L U=x)).card:ℝ) := by
      exact_mod_cast split
    _ ≤ ∑ _x∈V, B*(2:ℝ)^Fintype.card I := sum_le_sum (fun x _ => fiber x)
    _ = V.card*(B*(2:ℝ)^Fintype.card I) := by simp
    _ ≤ _ := by
      have bound : (V.card:ℝ)≤(2:ℝ)^Fintype.card J := by exact_mod_cast cards
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_right bound (show 0≤B*(2:ℝ)^Fintype.card I by positivity)

theorem binary_probability_restrict (L : Matrix I J (ZMod p)) (T : Finset J) :
    (binarySupports L).card≤(binarySupports (L.submatrix id (fun j : T => j.val))).card := by
  classical
  apply card_le_card
  intro U h
  apply mem_filter.mpr
  refine ⟨mem_univ _,?_⟩
  intro j
  simpa [rowSum,Finset.sum_apply] using (mem_filter.mp h).2 j.val

end
end Oddtown
