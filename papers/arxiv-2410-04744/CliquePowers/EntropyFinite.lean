import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

namespace CliquePowers
open Finset Real
noncomputable section
namespace Entropy

/-- A probability distribution on a finite alphabet. -/
structure Law (α : Type*) [Fintype α] where
  mass : α → ℝ
  nonneg : ∀ x, 0 ≤ mass x
  total : ∑ x, mass x = 1

variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]

def term (x : ℝ) := -(x * log x)
def nats (P : Law α) := ∑ x, term (P.mass x)
def bits (P : Law α) := nats P / log 2

@[simp] theorem term_zero : term 0 = 0 := by simp [term]

theorem term_mul (x y : ℝ) : term (x*y) = y*term x + x*term y := by
  by_cases hx : x=0 <;> by_cases hy : y=0 <;> simp [hx,hy,term,log_mul]
  ring

def support (P : Law α) : Finset α := by
  classical
  exact univ.filter (fun a => 0 < P.mass a)

@[simp] theorem mem_support (P : Law α) (a : α) : a∈support P ↔ 0<P.mass a := by
  classical
  simp [support]

theorem support_nonempty (P : Law α) : (support P).Nonempty := by
  by_contra! h
  have zero (a : α) : P.mass a = 0 := by
    apply le_antisymm _ (P.nonneg a)
    exact le_of_not_gt (fun pos => by simpa [h] using (mem_support P a).mpr pos)
  have := P.total
  simp [zero] at this

def uniform (s : Finset α) (ne : s.Nonempty) : Law α := by
  classical
  refine ⟨fun a => if a∈s then (s.card:ℝ)⁻¹ else 0,fun a => ?_,?_⟩
  · split <;> positivity
  · simp [(Nat.cast_pos.mpr (card_pos.mpr ne) : (0:ℝ)<s.card).ne']

@[simp] theorem uniform_mass (s : Finset α) (ne : s.Nonempty) (a : α) [Decidable (a∈s)] :
    (uniform s ne).mass a = if a∈s then (s.card:ℝ)⁻¹ else 0 := by
  classical
  simp only [uniform]
  congr

/-- Pointwise form of the logarithmic inequality used by Gibbs' bound. -/
private theorem point_gap {p q : ℝ} (hp : 0≤p) (hq : 0≤q) (abs : 0<p → 0<q) :
    0 ≤ q-p-p*(log q-log p) ∧ (q-p-p*(log q-log p)=0 ↔ p=q) := by
  rcases hp.eq_or_lt with e|pos
  · subst p; simp [hq,eq_comm]
  have other := abs pos
  have cancel : p*(q/p-1)=q-p := by field_simp
  have bound : p*(log q-log p) ≤ q-p := by
    have le := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos other pos)) pos.le
    rwa [log_div other.ne' pos.ne',cancel] at le
  refine ⟨by linarith,⟨?_,fun e => by simp [e]⟩⟩
  intro eq
  by_contra ne
  have diff : q/p ≠ 1 := fun h => ne (by linarith [(div_eq_iff pos.ne').mp h])
  have lt := mul_lt_mul_of_pos_left (log_lt_sub_one_of_pos (div_pos other pos) diff) pos
  rw [log_div other.ne' pos.ne',cancel] at lt
  linarith

/-- Cross entropy dominates entropy, with equality precisely for equal laws. -/
theorem gibbs (P Q : Law α) (abs : ∀ a, 0<P.mass a → 0<Q.mass a) :
    nats P ≤ -(∑ a, P.mass a * log (Q.mass a)) ∧
    (nats P = -(∑ a, P.mass a * log (Q.mass a)) ↔ ∀ a, P.mass a=Q.mass a) := by
  let g (a : α) := Q.mass a-P.mass a-P.mass a*(log (Q.mass a)-log (P.mass a))
  have point (a : α) := point_gap (P.nonneg a) (Q.nonneg a) (abs a)
  have identity : (∑ a, g a) = -(∑ a, P.mass a * log (Q.mass a))-nats P := by
    simp [g,nats,term,mul_sub,sum_sub_distrib,Q.total,P.total]
    ring
  have pos : 0≤∑ a, g a := sum_nonneg (fun a _ => (point a).1)
  refine ⟨by linarith,⟨?_,?_⟩⟩
  · intro e a
    have zero : ∑ a, g a = 0 := by linarith
    exact (point a).2.1 ((sum_eq_zero_iff_of_nonneg (fun a _ => (point a).1)).mp zero a (mem_univ _))
  · intro h
    have zero : ∑ a, g a = 0 := sum_eq_zero (fun a _ => (point a).2.2 (h a))
    linarith

theorem support_bound (P : Law α) :
    nats P ≤ log (support P).card ∧
    (nats P = log (support P).card ↔ ∀ a∈support P, P.mass a=((support P).card:ℝ)⁻¹) := by
  classical
  let S := support P
  let Q := uniform S (support_nonempty P)
  have qpos : 0<(S.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr (support_nonempty P))
  have enter (a : α) (ha : 0<P.mass a) : a∈S := (mem_support P a).mpr ha
  have vanish (a : α) (ha : a∉S) : P.mass a=0 :=
    le_antisymm (le_of_not_gt (fun h => ha (enter a h))) (P.nonneg a)
  have g := gibbs P Q (fun a pos => by simpa [Q,uniform_mass,enter a pos] using inv_pos.mpr qpos)
  have eq (a : α) : P.mass a*log (Q.mass a) = P.mass a*(-log S.card) := by
    by_cases inS : a∈S
    · simp [Q,uniform_mass,inS,log_inv]
    · simp [vanish a inS]
  change nats P ≤ log S.card ∧ (nats P = log S.card ↔ _)
  simp_rw [eq] at g
  rw [←sum_mul,P.total,one_mul,neg_neg] at g
  refine ⟨g.1,g.2.trans ⟨?_,?_⟩⟩
  · intro h a inS
    simpa [Q,uniform_mass,show a∈S from inS] using h a
  · intro h a
    by_cases inS : a∈S
    · simpa [Q,uniform_mass,inS] using h a inS
    · simp [Q,uniform_mass,inS,vanish a inS]

/-- Proposition 5 in the paper's base-two units. -/
theorem proposition5 (P : Law α) :
    bits P ≤ log (support P).card / log 2 ∧
    (bits P = log (support P).card / log 2 ↔
      ∀ a∈support P, P.mass a=((support P).card:ℝ)⁻¹) := by
  have two := log_pos (by norm_num : (1:ℝ)<2)
  exact ⟨div_le_div_of_nonneg_right (support_bound P).1 two.le,
    (div_left_inj' two.ne').trans (support_bound P).2⟩

end Entropy
end
end CliquePowers
