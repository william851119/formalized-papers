import TightJoints.Varieties.Separator

namespace TightJoints.Varieties.Sites
open Curves Module Finset
open KKEntropy.Questions.FlatCounts.Jets (advance advance_ge)
open scoped Classical
noncomputable section
variable {d : ℕ} {K P : Type*} [Field K] {V : Variety K d} {n : ℕ} (X : Sites V P)

private def includeDegree (V : Variety K d) (n : ℕ) : V.space n →ₗ[K] V.space (n+1) :=
  Submodule.inclusion (V.filtered_mono (Nat.le_succ n))
private theorem residual_image (v : P→ℕ) (n : ℕ) :
    (X.residual v n).map (includeDegree V n)=X.residual v (n+1) ⊓ (includeDegree V n).range := by
  ext f
  constructor
  · rintro ⟨g,hg,rfl⟩
    exact ⟨hg,⟨g,rfl⟩⟩
  · rintro ⟨hg,g,rfl⟩
    exact ⟨g,hg,rfl⟩

private theorem smallDimension (v : P→ℕ) (n : ℕ) :
    finrank K (X.residual v n)=finrank K ↥(X.residual v (n+1)⊓(includeDegree V n).range) := by
  rw [←X.residual_image]
  exact (Submodule.equivMapOfInjective (includeDegree V n) (Submodule.inclusion_injective _) (X.residual v n)).finrank_eq

def difference (v : P→ℕ) (n : ℕ) :=
  finrank K (X.residual v (n+1))-finrank K (X.residual v n)

private theorem dim_le (v : P→ℕ) (n : ℕ) :
    finrank K (X.residual v n) ≤ finrank K (X.residual v (n+1)) := by
  rw [X.smallDimension]
  exact Submodule.finrank_mono inf_le_left

theorem difference_antitone (n : ℕ) : Antitone (fun v => X.difference v n) := by
  intro v w le
  let U := X.residual v (n+1)
  let W := X.residual w (n+1)
  let S := (includeDegree V n).range
  have inc : W≤U := X.antitone (n+1) le
  have join := Submodule.finrank_mono (sup_le_sup_right inc S)
  have hu := Submodule.finrank_sup_add_finrank_inf_eq U S
  have hw := Submodule.finrank_sup_add_finrank_inf_eq W S
  simp only [difference,X.smallDimension _ n]
  change finrank K W-finrank K ↥(W⊓S)≤finrank K U-finrank K ↥(U⊓S)
  omega

theorem difference_bound (v : P→ℕ) (n : ℕ) :
    X.difference v n≤V.dimension (n+1)-V.dimension n := by
  have h := X.difference_antitone n (show (0 : P→ℕ)≤v from fun _ => Nat.zero_le _)
  change X.difference v n≤X.difference 0 n at h
  unfold difference at h
  rw [X.noConditions,X.noConditions,finrank_top,finrank_top] at h
  exact h

variable [DecidableEq P]

private theorem layer_difference (v : P→ℕ) (p : P) (n : ℕ) :
    X.increment (n+1) v p + X.difference (advance v p) n =
      X.increment n v p + X.difference v n := by
  have hi := X.rank_add v p (n+1)
  have lo := X.rank_add v p n
  have ix := X.dim_le v n
  have iy := X.dim_le (advance v p) n
  unfold difference
  omega

/-- Along any successive order layers at one point, the total change from
raising the degree bound is at most the dimension of the added degree. -/
theorem degree_layer_sum (p : P) (v : ℕ→P→ℕ) (n m : ℕ)
    (successive : ∀ i, advance (v i) p≤v (i+1)) :
    (∑ i∈range m,X.increment (n+1) (v i) p) + X.difference (v m) n ≤
      (∑ i∈range m,X.increment n (v i) p) + X.difference (v 0) n := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ,sum_range_succ]
    have drop := X.difference_antitone n (successive m)
    change X.difference (v (m+1)) n≤X.difference (advance (v m) p) n at drop
    have step := X.layer_difference (v m) p n
    omega

/-- Lipschitz estimate when another point receives one extra prior order.
The error is the next layer of the variety's Hilbert function. -/
theorem order_layer_sum {p q : P}
    (diff : p≠q) (v : ℕ→P→ℕ) (n m : ℕ) (successive : ∀ i, advance (v i) p≤v (i+1)) :
    (∑ i∈range m,X.increment (n+1) (v i) p) ≤
      (∑ i∈range m,X.increment (n+1) (advance (v i) q) p) + (V.dimension (n+1)-V.dimension n) := by
  have diff_n := X.degree_layer_sum p v n m successive
  have cap := X.difference_bound (v 0) n
  have sep := sum_le_sum (s:=range m) (fun i _ => X.separator n (v i) diff)
  omega

end
end TightJoints.Varieties.Sites
