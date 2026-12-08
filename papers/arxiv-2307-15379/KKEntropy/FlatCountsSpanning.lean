import KKEntropy.FlatCountsDetection

namespace KKEntropy.Questions.FlatCounts
open Kakeya MvPolynomial Finset Module Jets
open scoped Classical
noncomputable section
variable {P L K : Type*} [Field K] [Fintype P] {r n : ℕ}

/-- Replace each direction block successively, preserving the coefficients
already selected from the other blocks. -/
theorem select_blocks {I : Type*} [Fintype I] [DecidableEq I] {E : I → Type*}
    (good : (∀ i,E i) → Prop) (sel : ∀ i,Finset (E i))
    (start : ∃ u,good u)
    (step : ∀ u, good u → ∀ i, ∃ b∈sel i,good (Function.update u i b)) :
    ∃ u,good u ∧ ∀ i,u i∈sel i := by
  have run (S : Finset I) : ∃ u,good u ∧ ∀ i∈S,u i∈sel i := by
    induction S using Finset.induction_on with
    | empty =>
      obtain ⟨u,h⟩ := start
      exact ⟨u,h,by simp⟩
    | @insert i A fresh ih =>
      obtain ⟨u,yes,before⟩ := ih
      obtain ⟨b,chosen,after⟩ := step u yes i
      refine ⟨Function.update u i b,after,?_⟩
      intro j hj
      rcases mem_insert.mp hj with h|h
      · subst j; simpa using chosen
      · have ne : j≠i := fun eq => fresh (eq ▸ h)
        simpa [Function.update_of_ne ne] using before j h
  simpa using run univ

/-- Joint tests indexed by a product of the three selected jet families
give the global dimension bound once they detect every nonzero polynomial. -/
theorem dimension_of_detection (pick : P→Fin 3→L) (d : L→ℕ)
    (x : ∀ l,sites pick l→Fin (d l)→K) (tag : P→ℕ) (a : P→ℤ)
    (jet : ∀ p,(∀ i,Exponent (d (pick p i))) → Space K r n →ₗ[K] K)
    (det : ∀ f : Space K r n, f≠0 → ∃ p u,
      (∀ i,u i ∈ selected (x (pick p i)) (fun q => tag q.val) (fun q => a q.val) (site pick p i) n) ∧
      jet p u f ≠ 0) [DecidableEq P] :
    (n+r).choose r ≤ ∑ p,∏ i,counts pick d x tag n a p i := by
  classical
  let S (p : P) (i : Fin 3) :=
    selected (x (pick p i)) (fun q => tag q.val) (fun q => a q.val) (site pick p i) n
  let I := (p:P) × (∀ i,↥(S p i))
  let test : Space K r n →ₗ[K] (I→K) :=
    LinearMap.pi fun v => jet v.1 (fun i => (v.2 i).val)
  have inj : Function.Injective test := (injective_iff_map_eq_zero _).mpr fun f zero => by
    by_contra nz
    obtain ⟨p,u,mem,h⟩ := det f nz
    exact h (congrFun zero (⟨p,fun i => ⟨u i,mem i⟩⟩:I))
  calc
    (n+r).choose r = finrank K (Space K r n) := dimension.symm
    _ ≤ finrank K (I→K) := LinearMap.finrank_le_finrank_of_injective inj
    _ = ∑ p,∏ i,(S p i).card := by simp [I,finrank_fintype_fun_eq_card,Fintype.card_pi]
    _ ≤ ∑ p,∏ i,counts pick d x tag n a p i := by
      apply sum_le_sum
      intro p _
      apply prod_le_prod'
      intro i _
      unfold counts
      convert card_selected_le (x (pick p i)) (fun q => tag q.val)
        (fun q => a q.val) (site pick p i) n using 1
      all_goals first | rfl | congr 1

end
end KKEntropy.Questions.FlatCounts
