import BoxDichotomy.SeparatedBound

namespace BoxDichotomy
universe u

/-- Proposition 4.6. The perturbation preserves the canonical extremal
number, and the constant from the separated case also bounds this number. -/
theorem proposition4_6 (d : ℕ) (hd : 2≤d) :
    ∃ M : ℕ,0<M ∧ ∀ {P : Type u} [Fintype P],Fintype.card P=d →
      ∀ t : ℕ,2≤t → ∀ n : P→ℕ,
        z canonical n t=separatedZ n t ∧ z canonical n t≤M*g t n := by
  obtain ⟨M,pos,bound⟩ := proposition4_4 d hd
  refine ⟨M,pos,?_⟩
  intro P _ dim t ht n
  exact ⟨proposition4_6_eq n t,(proposition4_6_eq n t).le.trans (bound dim t ht n)⟩

end BoxDichotomy
