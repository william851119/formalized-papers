import BoxDichotomy.GeneralBound
import BoxDichotomy.Lower
import BoxDichotomy.OriginConstruction

namespace BoxDichotomy
open Filter Real
universe u v

/-- Theorem 1.1. The non-2-coherent branch has order t n^(r−1), with
constants depending only on r. The coherent branch gains log n / log log n
for every n beyond a threshold depending only on t. -/
theorem theorem1_1 (r : ℕ) (hr : 2≤r) :
    ∃ C : ℕ,0<C ∧ ∀ t : ℕ,2≤t → ∃ n₀ : ℕ,∀ n≥n₀,
      ∀ {P : Type u} [Fintype P], Fintype.card P=r →
      ∀ {D : Type v} [Fintype D] [Nonempty D] (F : P→Finset D),
      (¬TwoCoherent F →
        t*n^(r-1)≤2*z F (fun _=>n) t ∧ z F (fun _=>n) t≤C*(t*n^(r-1))) ∧
      (TwoCoherent F →
        (1/32:ℝ)*t*(n:ℝ)^(r-1)*log n/log (log n)≤z F (fun _=>n) t) := by
  obtain ⟨M,pos,upper⟩ := theorem3_1 r hr
  refine ⟨M*r,Nat.mul_pos pos (by omega),?_⟩
  intro t ht
  obtain ⟨N,coherent⟩ := coherent_construction_threshold t ht
  refine ⟨max N (t-1),?_⟩
  intro n hn P _ size D _ _ F
  have card : 2≤Fintype.card P := size ▸ hr
  letI : Nontrivial P := Fintype.one_lt_card_iff_nontrivial.mp card
  constructor
  · intro nc
    have lo := balanced_lower F (by omega : 0<t) ((le_max_right ..).trans hn)
    rw [size] at lo
    have hi := upper size D F t ht nc (fun _=>n)
    rw [g_const,size] at hi
    refine ⟨?_,?_⟩
    · calc t*n^(r-1) ≤ (2*(t-1))*n^(r-1) := Nat.mul_le_mul_right _ (by omega)
           _ = 2*((t-1)*n^(r-1)) := Nat.mul_assoc ..
           _ ≤ _ := Nat.mul_le_mul_left 2 lo
    · simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using hi
  · intro c
    obtain ⟨B,dir,free,lo⟩ := coherent n ((le_max_left ..).trans hn) F c card
    rw [size] at lo
    exact lo.trans (by exact_mod_cast le_z B dir free)

end BoxDichotomy
