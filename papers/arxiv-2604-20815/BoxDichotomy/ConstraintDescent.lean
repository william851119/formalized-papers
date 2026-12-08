import BoxDichotomy.ConstraintPath
import BoxDichotomy.RestrictedBound

namespace BoxDichotomy.Constraints
open Finset
open scoped Classical
noncomputable section
variable {P : Type*} [Fintype P] {V : P→Type*} [∀i,Fintype (V i)]

theorem restricted_count {B : Family P V} (sep : Separated B) {t : ℕ} (free : Free B t)
    (hd : 2≤Fintype.card P) (ht : 2≤t) (S : Domains V) (j : P)
    (star : ∀e∈constraints B S,e.1=j ∨ e.2=j) :
    (tuples B S).card≤27*g t (sizes S) := by
  rw [card_tuples]
  change edgeCount (on B S)≤27*g t (fun i=>(S i).card)
  simpa only [Fintype.card_coe] using proposition4_1 hd ht j (star_restricted sep S j star) (free_on free S)

theorem product_count (B : Family P V) (S : Domains V) : (tuples B S).card≤∏i,sizes S i := by
  simpa [card_tuples,sizes] using edgeCount_le (on B S)

/-- An all-partial branch strictly reduces the total size whenever some part is visited
and a hyperedge survives. -/
theorem size_descent {B : Family P V} {S T : Domains V} {b : ℕ} (hb : 2≤b)
    (sub : ∀i,T i⊆S i) (pos : 0<(tuples B T).card) (q : P→ℕ)
    (shrink : ∀i,sizes T i*b^(q i)≤sizes S i) (hit : ∃i,0<q i) :
    ∑i,sizes T i < ∑i,sizes S i := by
  obtain ⟨i,visit⟩ := hit
  obtain ⟨x,hx⟩ := card_pos.mp pos
  have nz : 0<sizes T i := card_pos.mpr ⟨x i,(mem_filter.mp hx).2.1 i⟩
  have factor : 2≤b^(q i) := hb.trans (by simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0<b) visit)
  have prodBound := Nat.mul_le_mul_left (sizes T i) factor
  have dec : sizes T i<sizes S i := (show sizes T i<sizes T i*b^(q i) by omega).trans_le (shrink i)
  exact sum_lt_sum (fun j _=>card_le_card (sub j)) ⟨i,mem_univ _,dec⟩

theorem visits_positive [Nonempty P] {q : P→ℕ} {e : ℕ} (pos : 0<e)
    (all : ∀j,e≤∑i∈univ.erase j,q i) : ∃i,0<q i := by
  by_contra! h
  have zero (i : P) : q i=0 := Nat.eq_zero_of_le_zero (h i)
  have := all (Classical.arbitrary P)
  simp only [zero,sum_const_zero] at this
  omega

end
end BoxDichotomy.Constraints
