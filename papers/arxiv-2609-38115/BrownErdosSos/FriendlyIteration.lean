import BrownErdosSos.DiamondSeed

namespace BrownErdosSos
open scoped Classical
noncomputable section

def FriendlyBound (r t a b : ℕ) (z : ℝ) : Prop :=
  ∃ (V : Type) (_ : Fintype V) (S : Seed V r t), Friendly S a b ∧ z≤S.ratio

/-- The iteration in Proposition 3.7. Each application of Lemma 3.8 raises
the girth parameter by two and incurs the specified loss in the packing ratio. -/
theorem friendly_iteration {r t : ℕ} (tr : t<r) (ht : 2≤t)
    (improve : ∀ (V : Type) [Fintype V] (S : Seed V r t) (a b : ℕ), Odd b → b+2≤a →
      Friendly S a b → ∀η : ℝ,0<η → FriendlyBound r t a (b+2) (S.ratio-η))
    (a b : ℕ) (η : ℝ) (pos : 0<η) :
    FriendlyBound r t a b (2/(2*(r.choose t:ℝ)-1)-η) := by
  let B := 2*(b/2)+1
  let A := max a B
  let target : ℝ := 2/(2*(r.choose t:ℝ)-1)
  have iter (j : ℕ) : 2*j+1≤A → ∀δ : ℝ,0<δ → FriendlyBound r t A (2*j+1) (target-δ) := by
    induction j with
    | zero =>
      intro _ δ positive
      refine ⟨_,_,Diamond.seed r t tr.le,Diamond.seed_friendly r t A tr ht,?_⟩
      rw [Diamond.seed_ratio r t tr]
      dsimp only [target]
      linarith
    | succ j ih =>
      intro fits δ positive
      have half : 0<δ/2 := by linarith
      obtain ⟨V,inst,S,old,ratio⟩ := ih (by omega) (δ/2) half
      obtain ⟨W,inst',T,new,better⟩ := improve V S A (2*j+1) ⟨j,rfl⟩ (by omega) old (δ/2) half
      refine ⟨W,inst',T,?_,by linarith⟩
      simpa only [show 2*(j+1)+1=2*j+1+2 by omega] using new
  obtain ⟨V,inst,S,friendly,ratio⟩ := iter (b/2) (le_max_right ..) η pos
  refine ⟨V,inst,S,friendly.mono (le_max_left ..) (by omega),ratio⟩

end
end BrownErdosSos
