import SmallVC.PolynomialBasis

namespace SmallVC.Polynomial
open Finset
open scoped Classical
noncomputable section

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The three conditions in Claim 4.3, with the auxiliary sets ordered by selection. -/
structure Admissible {d s : ℕ} (F : Finset (Finset α)) (B : Finset α → Finset α)
    (Y Z : Fin s → Finset α) : Prop where
  outside : ∀ i, Y i ∉ F
  size : ∀ i, (Y i).card=d+1
  sub : ∀ i, Z i⊆Y i
  zsize : ∀ i, (Z i).card=d
  newTrace : ∀ i, ∀ A∈F, Z i≠B A
  separated : ∀ i j, i≠j → ((Y i)∩(Y j)).card<d
  ordered : ∀ i j, i<j → ∀ A∈F, A∩Y i=Z i → A∩Y j≠B A

/-- Eliminate the family coefficients. The remaining matrix on the new
columns is upper triangular with nonzero diagonal. -/
theorem block_elimination {ι : Type*} [Fintype ι] {s : ℕ}
    (a : Fin s → ℝ) (b : ι → ℝ) (T R : ι → Fin s → ℝ)
    (top : ∀ i, a i = ∑ k, b k*T k i)
    (mid : ∀ k, b k = ∑ j, a j*R k j)
    (zero : ∀ i j, j ≤ i → ∀ k, T k i*R k j=0) :
    (∀ i, a i=0) ∧ (∀ k, b k=0) := by
  have gone : ∀ i, a i=0 := by
    by_contra! bad
    let support := univ.filter fun i => a i≠0
    obtain ⟨j,hj⟩ := bad
    have nonempty : support.Nonempty := ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩⟩
    let i := support.max' nonempty
    have ai : a i≠0 := (mem_filter.mp (show i∈support from max'_mem ..)).2
    apply ai
    rw [top]
    apply sum_eq_zero
    intro k _
    by_cases kt : T k i = 0
    · simp [kt]
    · have bk : b k=0 := by
        rw [mid]
        apply sum_eq_zero
        intro j _
        by_cases ji : j ≤ i
        · simp [(mul_eq_zero.mp (zero i j ji k)).resolve_left kt]
        · have aj : a j=0 := by
            by_contra non
            exact ji (le_max' support _ (mem_filter.mpr ⟨mem_univ _,non⟩))
          simp [aj]
      simp [bk]
  exact ⟨gone,fun k => by simp [mid k,gone]⟩

/-- After eliminating the two high-degree blocks, evaluate at an index
of smallest size with nonzero coefficient in the remaining block. -/
theorem low_elimination {d : ℕ} (c : ↥((univ : Finset (Finset α)).filter (fun S => S.card<d)) → ℝ)
    (row : ∀ X : Finset α, (∑ H, c H * (inc H.val X * ((X.card:ℝ)-d-1))) = 0) :
    ∀ H, c H = 0 := by
  by_contra! bad
  let S := univ.filter fun i => c i≠0
  obtain ⟨j,hj⟩ := bad
  obtain ⟨H,hH,minimal⟩ := S.exists_min_image (fun i => i.val.card)
    ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩⟩
  have small : H.val.card<d := (mem_filter.mp H.property).2
  have self := row H.val
  rw [sum_eq_single H] at self
  · have nzero : (H.val.card:ℝ)-(d:ℝ)-1≠0 := by
      have less : (H.val.card:ℝ)<d := by exact_mod_cast small
      linarith
    have cbad : c H≠0 := (mem_filter.mp hH).2
    simp [inc,cbad,nzero] at self
  · intro T _ ne
    by_cases sub : T.val⊆H.val
    · have strict := card_lt_card (ssubset_of_subset_of_ne sub (fun eq => ne (Subtype.ext eq)))
      have vanish : c T=0 := by
        by_contra non
        exact strict.not_ge (minimal _ (mem_filter.mpr ⟨mem_univ _,non⟩))
      simp [vanish]
    · simp [inc,sub]
  · simp

end
end SmallVC.Polynomial
