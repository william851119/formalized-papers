import SmallVC.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace SmallVC.Polynomial
open Finset
open scoped Classical
noncomputable section

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Squarefree monomial coefficients indexed by the subsets of degree at most d. -/
abbrev Low (α : Type*) [Fintype α] [DecidableEq α] (d : ℕ) :=
  ↥((univ : Finset (Finset α)).filter (fun S => S.card ≤ d))
abbrev Coeff (α : Type*) [Fintype α] [DecidableEq α] (d : ℕ) := Low α d → ℝ

def inc (S X : Finset α) : ℝ := if S⊆X then 1 else 0

def eval (d : ℕ) (X : Finset α) : Coeff α d →ₗ[ℝ] ℝ where
  toFun P := ∑ T, P T * inc T.val X
  map_add' P Q := by simp [add_mul, sum_add_distrib]
  map_smul' r P := by simp [Finset.mul_sum, mul_assoc]

def monomial (d : ℕ) (S : Finset α) : Coeff α d := fun T => if T.val = S then 1 else 0

theorem eval_monomial {S : Finset α} {d : ℕ} (deg : S.card≤d) (X : Finset α) :
    eval d X (monomial d S) = inc S X := by
  let s : Low α d := ⟨S,mem_filter.mpr ⟨mem_univ _,deg⟩⟩
  have term (T : Low α d) : monomial d S T * inc T.val X = if T=s then inc S X else 0 := by
    by_cases h : T=s
    · subst T; simp [monomial,s]
    · have ne : T.val≠S := fun e => h (Subtype.ext e)
      simp [monomial,h,ne]
  change (∑ T, monomial d S T * inc T.val X) = _
  simp only [term,sum_ite_eq',mem_univ,if_true]

omit [Fintype α] in
private theorem inc_insert (a : α) (S X : Finset α) :
    inc (insert a S) X = (if a∈X then 1 else 0 : ℝ) * inc S X := by
  by_cases ha : a∈X <;> by_cases h : S⊆X <;> simp [inc,ha,h,insert_subset_iff]

/-- Expanding the missing-trace polynomial cancels its unique top monomial. -/
theorem exists_trace_polynomial (d : ℕ) (B D : Finset α) (dis : Disjoint B D)
    (degree : (B∪D).card ≤ d+1) :
    ∃ P : Coeff α d, ∀ X : Finset α, eval d X P =
      inc B X * (∏ i∈D, ((if i∈X then 1 else 0 : ℝ)-1)) - inc (B∪D) X := by
  induction D using Finset.induction_on generalizing B with
  | empty => exact ⟨0, by simp⟩
  | @insert a D fresh ih =>
    have ha : a∉B := fun h => Finset.disjoint_left.mp dis h (mem_insert_self ..)
    have apart : Disjoint B D := dis.mono_right (subset_insert ..)
    have both : Disjoint (insert a B) D := Finset.disjoint_left.mpr (by
      intro x hx hD
      rcases mem_insert.mp hx with rfl|m
      · exact fresh hD
      · exact Finset.disjoint_left.mp apart m hD)
    have outside : a∉B∪D := by simp [ha,fresh]
    rw [union_insert,card_insert_of_notMem outside] at degree
    have small : (B∪D).card≤d := by omega
    obtain ⟨P,hP⟩ := ih (insert a B) both (by simp [insert_union, card_insert_of_notMem outside]; omega)
    obtain ⟨Q,hQ⟩ := ih B apart (by omega)
    refine ⟨P-Q-monomial d (B∪D),?_⟩
    intro X
    rw [map_sub,map_sub,hP,hQ,eval_monomial small,prod_insert fresh,insert_union,union_insert,
      inc_insert,inc_insert]
    ring

omit [Fintype α] in
private theorem trace_value (D X : Finset α) :
    (∏ i∈D, ((if i∈X then 1 else 0 : ℝ)-1)) =
      if Disjoint D X then (-1:ℝ)^D.card else 0 := by
  by_cases h : Disjoint D X
  · rw [if_pos h]
    calc _ = ∏ _i∈D, (-1:ℝ) := prod_congr rfl fun i hi => by simp [Finset.disjoint_left.mp h hi]
         _ = _ := by simp
  · rw [if_neg h]
    obtain ⟨i,hi,hx⟩ := Finset.not_disjoint_iff.mp h
    exact prod_eq_zero hi (by simp [hx])

/-- Evaluation of the degree-d column associated with an absent trace B of A. -/
theorem exists_family_column {d : ℕ} (A B : Finset α) (sub : B⊆A) (sz : A.card=d+1) :
    ∃ P : Coeff α d, ∀ X : Finset α, eval d X P =
      (if A∩X=B then (-1:ℝ)^(A\B).card else 0) - inc A X := by
  obtain ⟨P,hP⟩ := exists_trace_polynomial d B (A\B) disjoint_sdiff
    (by rw [union_sdiff_of_subset sub,sz])
  refine ⟨P,fun X => ?_⟩
  rw [hP,union_sdiff_of_subset sub,trace_value]
  have iff : A∩X=B ↔ B⊆X ∧ Disjoint (A\B) X := by
    constructor
    · intro h
      refine ⟨h ▸ inter_subset_right,Finset.disjoint_left.mpr ?_⟩
      intro x hx m
      exact (mem_sdiff.mp hx).2 (h ▸ (mem_inter.mpr ⟨(mem_sdiff.mp hx).1,m⟩))
    · intro ⟨b,dis⟩
      apply Subset.antisymm _ (subset_inter sub b)
      intro x hx
      by_contra h
      exact Finset.disjoint_left.mp dis (mem_sdiff.mpr ⟨(mem_inter.mp hx).1,h⟩) (mem_inter.mp hx).2
  by_cases b : B⊆X <;> by_cases h : Disjoint (A\B) X <;> simp [iff,inc,b,h]

/-- The auxiliary low-degree column vanishes on the (d+1)-slice. -/
theorem exists_low_column {d : ℕ} (H : Finset α) (size : H.card<d) :
    ∃ P : Coeff α d, ∀ X : Finset α, eval d X P = inc H X * ((X.card:ℝ)-d-1) := by
  let D := (univ : Finset α) \ H
  refine ⟨(∑ i∈D, monomial d (insert i H)) + ((H.card:ℝ)-d-1) • monomial d H,?_⟩
  intro X
  rw [map_add,map_sum,map_smul,eval_monomial size.le]
  have e (i : α) : eval d X (monomial d (insert i H)) =
      (if i∈X then 1 else 0 : ℝ) * inc H X := by
    rw [eval_monomial ((card_insert_le ..).trans (by omega)),inc_insert]
  simp only [e,←sum_mul,smul_eq_mul]
  by_cases sub : H⊆X
  · have filter : D.filter (·∈X)=X\H := by ext i; simp [D,and_comm]
    have count : (∑ i∈D, if i∈X then 1 else 0 : ℝ) = (X.card : ℝ)-H.card := by
      rw [sum_boole,filter,card_sdiff_of_subset sub,Nat.cast_sub (card_le_card sub)]
    rw [count]
    simp [inc,sub]; ring
  · simp [inc,sub]

end
end SmallVC.Polynomial
