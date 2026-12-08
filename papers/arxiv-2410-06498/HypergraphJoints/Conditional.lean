import KKEntropy.RainbowGibbs
import KKEntropy.EntropyFormulas

namespace HypergraphJoints
open CliquePowers.Entropy Finset Real
open scoped Classical
noncomputable section
variable {Ω α β : Type*} [Fintype Ω] [Fintype α] [Fintype β]

/-- Lemma 2.4 on its finite branch, written in natural logarithms. A zero predictor
on a positive-mass observation has infinite cross-entropy. -/
theorem conditional_log_bound (P : Law Ω) (s : Ω → α) (t : Ω → β) (x : α → β → ℝ)
    {A : ℝ} (ha : 0 < A) (hx : ∀ i j, 0 ≤ x i j) (rows : ∀ i, ∑ j, x i j ≤ A)
    (positive : ∀ a, 0 < P.mass a → 0 < x (s a) (t a)) :
    given P t s - log A ≤ -∑ a, P.mass a * log (x (s a) (t a)) := by
  have bound := KKEntropy.Rainbow.conditional_cross_entropy P s t (fun i j => x i j / A)
    (fun i j => div_nonneg (hx i j) ha.le)
    (fun i => by rw [←sum_div]; exact (div_le_one ha).mpr (rows i))
    (fun a h => div_pos (positive a h) ha)
  have each (a : Ω) : P.mass a * log (x (s a) (t a) / A) =
      P.mass a * log (x (s a) (t a)) - P.mass a * log A := by
    rcases (P.nonneg a).eq_or_lt with z|hp
    · simp [←z]
    · rw [log_div (positive a hp).ne' ha.ne', mul_sub]
  simp_rw [each] at bound
  rw [sum_sub_distrib, ← sum_mul, P.total, one_mul] at bound
  linarith

theorem lemma2_4 (P : Law Ω) (s : Ω → α) (t : Ω → β) (x : α → β → ℝ)
    {A : ℝ} (ha : 0 < A) (hx : ∀ i j, 0 ≤ x i j) (rows : ∀ i, ∑ j, x i j ≤ A)
    (positive : ∀ a, 0 < P.mass a → 0 < x (s a) (t a)) :
    given P t s / log 2 - log A / log 2 ≤
      -∑ a, P.mass a * (log (x (s a) (t a)) / log 2) := by
  simp_rw [← mul_div_assoc, ← sum_div, ← neg_div, ← sub_div]
  exact div_le_div_of_nonneg_right (conditional_log_bound P s t x ha hx rows positive)
    (log_nonneg (by norm_num))

/-- Independent draw from two finite laws. -/
def independent (P : Law α) (Q : Law β) : Law (α × β) where
  mass u := P.mass u.1 * Q.mass u.2
  nonneg u := mul_nonneg (P.nonneg _) (Q.nonneg _)
  total := by simp [Fintype.sum_prod_type, ←mul_sum, Q.total, P.total]

theorem independent_first (P : Law α) (Q : Law β) :
    push (independent P Q) Prod.fst = P := by
  apply Law.ext_mass
  intro a
  rw [push_mass, Fintype.sum_prod_type]
  simp [independent, ← mul_sum, Q.total]

theorem independent_second (P : Law α) (Q : Law β) :
    push (independent P Q) Prod.snd = Q := by
  apply Law.ext_mass
  intro b
  rw [push_mass, Fintype.sum_prod_type]
  simp [independent, ← sum_mul, P.total]

theorem independent_eta (P : Law α) (Q : Law β) : nats (independent P Q) = nats P + nats Q := by
  unfold nats
  rw [Fintype.sum_prod_type]
  simp only [independent, term_mul, sum_add_distrib, ←sum_mul, ←mul_sum, P.total, Q.total,
    one_mul, sum_add_distrib]

end
end HypergraphJoints
