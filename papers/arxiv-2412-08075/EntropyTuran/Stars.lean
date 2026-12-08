import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.Mul
import Mathlib.Data.Real.Basic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Maps

namespace EntropyTuran
open Finset SimpleGraph
open scoped BigOperators

/-- The center is `none`, and the leaves are indexed by `Fin i`. -/
def star (i : ℕ) : SimpleGraph (Option (Fin i)) where
  Adj a b := a.isSome ≠ b.isSome
  symm := ⟨fun _ _ h => Ne.symm h⟩
  loopless := ⟨fun _ h => h rfl⟩

noncomputable section
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- Probability that a uniformly sampled map preserves all edges. -/
def homDensity {W : Type*} [Fintype W] (H : SimpleGraph W) : ℝ :=
  (Nat.card (H →g G) : ℝ) / (Fintype.card V : ℝ) ^ Fintype.card W

/-- A homomorphism chooses the center, then a neighbor independently for each leaf. -/
def starHomEquiv (i : ℕ) :
    (star i →g G) ≃ (Σ v : V, Fin i → G.neighborSet v) where
  toFun f := ⟨f none, fun j => ⟨f (some j), f.map_rel' (by exact Bool.false_ne_true : (star i).Adj none (some j))⟩⟩
  invFun x := {
    toFun := fun a => a.elim x.1 (fun j => (x.2 j).1)
    map_rel' := by
      rintro (_ | a) (_ | b) h
      · exact (h rfl).elim
      · exact (x.2 b).2
      · exact SimpleGraph.Adj.symm (x.2 a).2
      · exact (h rfl).elim }
  left_inv f := by ext (_ | a) <;> rfl
  right_inv x := by cases x; rfl

variable [DecidableRel G.Adj]

theorem starHom_count (i : ℕ) :
    Nat.card (star i →g G) = ∑ v, G.degree v ^ i := by
  rw [Nat.card_congr (starHomEquiv G i), Nat.card_eq_fintype_card, Fintype.card_sigma]
  simp [G.card_neighborSet_eq_degree]

theorem starDensity_eq_mean (i : ℕ) :
    homDensity G (star i) =
      ∑ v, (Fintype.card V : ℝ)⁻¹ * ((G.degree v : ℝ) / Fintype.card V) ^ i := by
  rw [homDensity, starHom_count]
  simp only [Fintype.card_option, Fintype.card_fin, Nat.cast_sum, Nat.cast_pow,
    div_eq_mul_inv, mul_comm, pow_succ, mul_inv_rev]
  rw [Finset.mul_sum]
  simp only [mul_pow, inv_pow, mul_assoc]

/-- Lemma 2.1. The one-leaf star is a single edge. -/
theorem lemma2_1 [Nonempty V] (i : ℕ) :
    homDensity G (star 1) ^ i ≤ homDensity G (star i) := by
  have hn : (Fintype.card V : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hw : ∑ _v : V, (Fintype.card V : ℝ)⁻¹ = 1 := by simp [hn]
  have hj := (convexOn_pow (𝕜 := ℝ) i).map_sum_le (t := Finset.univ)
    (w := fun _ : V => (Fintype.card V : ℝ)⁻¹)
    (p := fun v => (G.degree v : ℝ) / Fintype.card V)
    (fun _ _ => by positivity) hw (fun v _ => by
      change (0 : ℝ) ≤ (G.degree v : ℝ) / Fintype.card V
      positivity)
  simpa only [starDensity_eq_mean, pow_one, smul_eq_mul] using hj

end
end EntropyTuran
