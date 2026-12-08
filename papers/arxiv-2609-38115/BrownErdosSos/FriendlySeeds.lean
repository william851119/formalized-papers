import BrownErdosSos.ConflictDichotomy
import BrownErdosSos.RandomAlteration

namespace BrownErdosSos
open Finset Alteration
open scoped Classical
noncomputable section

/-- Lemma 3.13. The same realization supplies enough surviving maps and
controls the number of sampled auxiliary edges. -/
theorem lemma3_13 {V : Type} [Fintype V] {r t a b : ℕ} (S : Seed V r t)
    (ht : 2≤t) (tr : t<r) (old : Friendly S a b) (odd : Odd b) (width : b+2≤a)
    (danger : (dangerous S b).Nonempty) {Λ : ℝ} (Λpos : 0<Λ) :
    ∃δ : ℝ,0<δ ∧ δ≤1 ∧ Λ*δ≤1 ∧ ∃M : ℕ,0<M ∧ ∀N≥M,∃ω,Alteration.Realizes S a b N (Λ*δ) Λ ω := by
  apply realization_from_savings S (by omega) tr danger Λpos
  intro N q _ _ F c h
  exact (recorded_dichotomy tr (by omega) old odd width h).imp_right fun h=>⟨h.2.1.ge,h.2.2⟩

/-- Lemma 3.8. Raising the girth parameter by two costs arbitrarily little in the seed ratio. -/
theorem lemma3_8 {V : Type} [Fintype V] {r t a b : ℕ} (S : Seed V r t)
    (ht : 2≤t) (tr : t<r) (old : Friendly S a b) (odd : Odd b) (width : b+2≤a)
    (η : ℝ) (loss : 0<η) : FriendlyBound r t a (b+2) (S.ratio-η) := by
  apply improvement_from_savings S ht tr old width η loss
  intro N q _ _ F c h
  exact (recorded_dichotomy tr (by omega) old odd width h).imp_right fun h=>⟨h.2.1.ge,h.2.2⟩

/-- Proposition 3.7. Starting with the diamond gives a friendly seed of any
prescribed parameters with ratio approaching the diamond ratio. -/
theorem proposition3_7 {r t : ℕ} (ht : 2≤t) (tr : t<r) (a b : ℕ) (η : ℝ) (loss : 0<η) :
    FriendlyBound r t a b (2/(2*(r.choose t:ℝ)-1)-η) :=
  friendly_iteration tr ht (fun _ _ S _ _ odd width old=>lemma3_8 S ht tr old odd width) a b η loss

end
end BrownErdosSos
