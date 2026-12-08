import BoxDichotomy.CanonicalBound
import BoxDichotomy.DimensionInduction
import BoxDichotomy.LineBound

namespace BoxDichotomy
universe u v

/-- Theorem 3.1. The upper-bound constant is chosen from the number of
parts alone. The same constant applies in every positive ambient dimension,
to every non-2-coherent direction vector and all part sizes. -/
theorem theorem3_1 (r : ℕ) (hr : 2≤r) :
    ∃ M : ℕ,0<M ∧ ∀ {P : Type u} [Fintype P], Fintype.card P=r →
      ∀ (D : Type v) [Fintype D] [Nonempty D] (F : P→Finset D) (t : ℕ),
      2≤t → ¬TwoCoherent F → ∀ n : P→ℕ,z F n t≤M*g t n := by
  obtain ⟨K,pos,canon⟩ := proposition4_6 r hr
  let M := max K (4^(r-1))
  refine ⟨M,pos.trans_le (le_max_left ..),?_⟩
  intro P _ size D _ _ F t ht nc n
  have card : 2≤Fintype.card P := size ▸ hr
  letI : Nonempty P := Fintype.card_pos_iff.mp (by omega)
  apply upper_induction t M _ _ D F n nc
  · intro T _ _ _ G m
    have line := theorem4_7 card ht G m
    rw [size] at line
    exact line.trans (Nat.mul_le_mul_right _ (le_max_right ..))
  · intro m
    exact (canon size t ht m).2.trans (Nat.mul_le_mul_right _ (le_max_left ..))

end BoxDichotomy
