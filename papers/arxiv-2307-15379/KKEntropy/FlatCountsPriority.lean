import KKEntropy.FlatCountsLayers

namespace KKEntropy.Questions.FlatCounts.Jets
open Kakeya Module Finset
open scoped Classical
noncomputable section
variable {K P : Type*} [Field K] [DecidableEq P] {k : ℕ}

/-- Order conditions already seen just before the visit of order r at p.
A fixed numerical label resolves simultaneous visits across all flats. -/
def before (label : P→ℕ) (handicap : P→ℤ) (p : P) (r : ℕ) (q : P) :=
  ((r:ℤ)-handicap p+handicap q+if label q<label p then 1 else 0).toNat

omit [DecidableEq P] in
theorem before_self (ℓ : P→ℕ) (a : P→ℤ) (p : P) (r : ℕ) : before ℓ a p r p=r := by
  simp [before]

theorem before_succ (ℓ : P→ℕ) (a : P→ℤ) (p : P) (r : ℕ) :
    advance (before ℓ a p r) p≤before ℓ a p (r+1) := by
  intro q
  by_cases eq : q=p
  · subst q; simp [advance,before_self]
  · simp only [advance,Function.update_of_ne eq,before,Nat.cast_add,Nat.cast_one]
    split <;> omega

/-- The finite sum of nonredundant rank increments assigned to a point
in the flat by the additive degree handicaps. -/
def assigned (x : P→Fin k→K) (ℓ : P→ℕ) (a : P→ℤ) (n : ℕ) (p : P) :=
  ∑ r∈range (n+1),increment x n (before ℓ a p r) p

theorem assigned_bounded (x : P→Fin k→K) (ℓ : P→ℕ) (a : P→ℤ) (n : ℕ) {p q : P}
    (far : a p<a q-n) : assigned x ℓ a n p=0 := by
  apply sum_eq_zero
  intro r hr
  have big : n<before ℓ a p r q := by unfold before; split <;> omega
  unfold increment
  rw [exhausted x _ big]
  simp

theorem assigned_mono (x : P→Fin k→K) (ℓ : P→ℕ) (a b : P→ℤ) (n : ℕ) {p : P}
    (relative : ∀ q,a p-a q≤b p-b q) : assigned x ℓ a n p≤assigned x ℓ b n p := by
  apply sum_le_sum
  intro r _
  apply increment_antitone x n _ (by simp [before_self])
  intro q
  have := relative q
  apply Int.toNat_le_toNat
  omega

/-- One unit of handicap at another point changes the total number of
selected conditions by at most one polynomial-degree layer. -/
theorem assigned_unit (x : P→Fin k→K) (inj : Function.Injective x) (ℓ : P→ℕ)
    (a : P→ℤ) (n : ℕ) {p q : P} (diff : p≠q) :
    let b := Function.update a q (a q+1)
    assigned x ℓ b (n+1) p≤assigned x ℓ a (n+1) p ∧
    assigned x ℓ a (n+1) p≤assigned x ℓ b (n+1) p+((n+1+k).choose k-(n+k).choose k) := by
  let b := Function.update a q (a q+1)
  have bp : b p=a p := Function.update_of_ne diff ..
  constructor
  · apply assigned_mono
    intro j; by_cases eq : j=q <;> simp [diff,eq]; omega
  · let v := before ℓ a p
    have cap := order_layer_sum x inj diff v n (n+2) (before_succ ℓ a p)
    have step (r : ℕ) : increment x (n+1) (advance (v r) q) p ≤ increment x (n+1) (before ℓ b p r) p := by
      apply increment_antitone x (n+1) _ (by simp [advance,diff,v,before_self])
      intro j
      by_cases eq : j=q
      · subst j
        simp only [advance,Function.update_self,before,bp,Function.update_self,b,v]
        split <;> omega
      · simp [advance,eq,v,before,b,diff]
    exact cap.trans (Nat.add_le_add_right (sum_le_sum (fun r _ => step r)) _)

end
end KKEntropy.Questions.FlatCounts.Jets
