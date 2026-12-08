import KKEntropy.FlatCountsSeparator

namespace KKEntropy.Questions.FlatCounts.Jets
open Kakeya MvPolynomial Module Finset
open scoped Classical
noncomputable section
variable {K P : Type*} [Field K] {k n : ℕ}

private def includeDegree : Space K k n →ₗ[K] Space K k (n+1) :=
  Submodule.inclusion (fun _ h _ ha => mem_boundedExponents.mpr ((mem_boundedExponents.mp (h ha)).trans (Nat.le_succ n)))

private theorem include_injective : Function.Injective (includeDegree (K:=K) (k:=k) (n:=n)) :=
  Submodule.inclusion_injective _

private theorem residual_image (x : P→Fin k→K) (v : P→ℕ) (n : ℕ) :
    (residual x v n).map includeDegree=residual x v (n+1) ⊓ includeDegree.range := by
  ext f
  constructor
  · rintro ⟨g,hg,rfl⟩
    exact ⟨hg,⟨g,rfl⟩⟩
  · rintro ⟨hg,g,rfl⟩
    exact ⟨g,hg,rfl⟩

private theorem smallDimension (x : P→Fin k→K) (v : P→ℕ) (n : ℕ) :
    finrank K (residual x v n)=finrank K ↥(residual x v (n+1)⊓includeDegree.range) := by
  rw [←residual_image]
  exact (Submodule.equivMapOfInjective includeDegree include_injective (residual x v n)).finrank_eq

def difference (x : P→Fin k→K) (v : P→ℕ) (n : ℕ) :=
  finrank K (residual x v (n+1))-finrank K (residual x v n)

private theorem dim_le (x : P→Fin k→K) (v : P→ℕ) (n : ℕ) :
    finrank K (residual x v n) ≤ finrank K (residual x v (n+1)) := by
  letI : Module.Finite K (Space K k (n+1)) := Module.Finite.of_basis
    (basisRestrictSupport K (boundedExponents k (n+1) : Set (Exponent k)))
  rw [smallDimension]
  exact Submodule.finrank_mono inf_le_left

theorem difference_antitone (x : P→Fin k→K) (n : ℕ) : Antitone (fun v => difference x v n) := by
  letI : Module.Finite K (Space K k (n+1)) := Module.Finite.of_basis
    (basisRestrictSupport K (boundedExponents k (n+1) : Set (Exponent k)))
  intro v w le
  let U := residual x v (n+1)
  let W := residual x w (n+1)
  let S := (includeDegree (K:=K) (k:=k) (n:=n)).range
  have inc : W≤U := antitone x (n+1) le
  have join := Submodule.finrank_mono (sup_le_sup_right inc S)
  have hu := Submodule.finrank_sup_add_finrank_inf_eq U S
  have hw := Submodule.finrank_sup_add_finrank_inf_eq W S
  simp only [difference,smallDimension x _ n]
  change finrank K W-finrank K ↥(W⊓S)≤finrank K U-finrank K ↥(U⊓S)
  omega

theorem noConditions (x : P→Fin k→K) (n : ℕ) : residual x 0 n=⊤ := by
  apply top_unique
  intro f hf p a ha
  exact False.elim (Nat.not_lt_zero _ ha)

theorem difference_bound (x : P→Fin k→K) (v : P→ℕ) (n : ℕ) :
    difference x v n≤(n+1+k).choose k-(n+k).choose k := by
  have h := difference_antitone x n (show (0 : P→ℕ)≤v from fun _ => Nat.zero_le _)
  change difference x v n≤difference x 0 n at h
  unfold difference at h
  rw [noConditions,noConditions,finrank_top,finrank_top,dimension,dimension] at h
  exact h

variable [DecidableEq P]

private theorem rank_add (x : P→Fin k→K) (v : P→ℕ) (p : P) (n : ℕ) :
    increment x n v p + finrank K (residual x (advance v p) n) = finrank K (residual x v n) := by
  letI : Module.Finite K (Space K k n) := Module.Finite.of_basis
    (basisRestrictSupport K (boundedExponents k n : Set (Exponent k)))
  exact Nat.sub_add_cancel (Submodule.finrank_mono (antitone x n (advance_ge v p)))

private theorem layer_difference (x : P→Fin k→K) (v : P→ℕ) (p : P) (n : ℕ) :
    increment x (n+1) v p + difference x (advance v p) n =
      increment x n v p + difference x v n := by
  have hi := rank_add x v p (n+1)
  have lo := rank_add x v p n
  have ix := dim_le x v n
  have iy := dim_le x (advance v p) n
  unfold difference
  omega

/-- Along any successive order layers at one point, the total change from
raising the degree bound is at most the dimension of the added degree. -/
theorem degree_layer_sum (x : P→Fin k→K) (p : P) (v : ℕ→P→ℕ) (n m : ℕ)
    (successive : ∀ i, advance (v i) p≤v (i+1)) :
    (∑ i∈range m,increment x (n+1) (v i) p) + difference x (v m) n ≤
      (∑ i∈range m,increment x n (v i) p) + difference x (v 0) n := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ,sum_range_succ]
    have drop := difference_antitone x n (successive m)
    change difference x (v (m+1)) n≤difference x (advance (v m) p) n at drop
    have step := layer_difference x (v m) p n
    omega

/-- Lipschitz estimate when another point receives one extra prior order.
The error is n+2 for a plane at degree n+1, and one for a line. -/
theorem order_layer_sum (x : P→Fin k→K) (inj : Function.Injective x) {p q : P}
    (diff : p≠q) (v : ℕ→P→ℕ) (n m : ℕ) (successive : ∀ i, advance (v i) p≤v (i+1)) :
    (∑ i∈range m,increment x (n+1) (v i) p) ≤
      (∑ i∈range m,increment x (n+1) (advance (v i) q) p) + ((n+1+k).choose k-(n+k).choose k) := by
  have diff_n := degree_layer_sum x p v n m successive
  have cap := difference_bound x (v 0) n
  have sep := sum_le_sum (s:=range m) (fun i _ => separator x inj n (v i) diff)
  omega

end
end KKEntropy.Questions.FlatCounts.Jets
