import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.Finsupp.Order
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith

/-! The weighted adjacent-degree count in the proof of Lemma 2.9.
The unused degree is the exponent of the homogenizing variable. -/

open Finset Finsupp
open scoped Classical BigOperators
namespace Nikodym

variable {d : ℕ}
private abbrev Exponents (d : ℕ) := Fin d →₀ ℕ

noncomputable def throughDegree (S : Set (Exponents d)) (D : ℕ) : Finset (Exponents d) :=
  ((Finsupp.finite_of_degree_le D).subset (show {a | a ∈ S ∧ a.degree ≤ D} ⊆ _ from
    fun _ ha => ha.2)).toFinset

@[simp] theorem mem_throughDegree {S : Set (Exponents d)} {D : ℕ} {a : Exponents d} :
    a ∈ throughDegree S D ↔ a ∈ S ∧ a.degree ≤ D := Set.Finite.mem_toFinset _

private theorem coordinate_edges (S : Set (Exponents d)) (down : IsLowerSet S) (D : ℕ) (i : Fin d) :
    (∑ a ∈ throughDegree S (D+1), a i) ≤ ∑ b ∈ throughDegree S D, (b i+1) := by
  let U := throughDegree S D
  let T := throughDegree S (D+1)
  let e : Exponents d ↪ Exponents d :=
    ⟨fun b => b + single i 1, fun _ _ h => add_right_cancel h⟩
  have incl : T.filter (fun a => 0 < a i) ⊆ U.map e := by
    intro a ha
    obtain ⟨ha,hi⟩ := Finset.mem_filter.mp ha
    obtain ⟨hs,hd⟩ := mem_throughDegree.mp ha
    have hle : single i 1 ≤ a := Finsupp.single_le_iff.mpr hi
    let b := a - single i 1
    have eqv : b + single i 1 = a := tsub_add_cancel_of_le hle
    refine Finset.mem_map.mpr ⟨b,mem_throughDegree.mpr ⟨down (tsub_le_self : b ≤ a) hs,?_⟩,eqv⟩
    rw [← eqv, map_add, degree_single] at hd
    omega
  calc
    (∑ a ∈ T, a i) = ∑ a ∈ T.filter (fun a => 0 < a i), a i := by
      rw [Finset.sum_filter]
      exact Finset.sum_congr rfl (fun a _ => by by_cases h : 0<a i <;> simp_all)
    _ ≤ ∑ a ∈ U.map e, a i := Finset.sum_le_sum_of_subset_of_nonneg incl (fun _ _ _ => Nat.zero_le _)
    _ = ∑ b ∈ U, (b i+1) := by simp [e]

/-- Standard-monomial sets are lower sets. This double count is valid for any
lower set of exponents and for every degree, including zero. -/
theorem weighted_monomial_growth (S : Set (Exponents d)) (down : IsLowerSet S) (D : ℕ) :
    (D+1)*(throughDegree S (D+1)).card ≤ (D+d+1)*(throughDegree S D).card := by
  let U := throughDegree S D
  let T := throughDegree S (D+1)
  let pad (a : Exponents d) := D+1-a.degree
  have incl : U ⊆ T := fun a h => mem_throughDegree.mpr
    ⟨(mem_throughDegree.mp h).1, (mem_throughDegree.mp h).2.trans (Nat.le_succ _)⟩
  have padding : (∑ a ∈ T, pad a) = ∑ a ∈ U, pad a := by
    symm
    apply Finset.sum_subset incl
    intro a ha hu
    have h := mem_throughDegree.mp ha
    by_contra hne
    exact hu (mem_throughDegree.mpr ⟨h.1,by unfold pad at hne; omega⟩)
  have shifts : (∑ a ∈ T, ∑ i, a i) ≤ ∑ b ∈ U, ∑ i, (b i+1) := by
    rw [Finset.sum_comm, Finset.sum_comm (s := U)]
    exact Finset.sum_le_sum fun i _ => coordinate_edges S down D i
  calc
    (D+1)*T.card = ∑ a ∈ T, (pad a + ∑ i, a i) := by
      rw [show (D+1)*T.card = ∑ _a ∈ T, (D+1) by simp [Nat.mul_comm]]
      apply Finset.sum_congr rfl
      intro a ha
      rw [← Finsupp.degree_eq_sum]
      exact (Nat.sub_add_cancel (mem_throughDegree.mp ha).2).symm
    _ ≤ ∑ b ∈ U, (pad b + ∑ i, (b i+1)) := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, padding]
      exact Nat.add_le_add_left shifts _
    _ = (D+d+1)*U.card := by
      rw [show (D+d+1)*U.card = ∑ _b ∈ U, (D+d+1) by simp [Nat.mul_comm]]
      apply Finset.sum_congr rfl
      intro b hb
      have hd := (mem_throughDegree.mp hb).2
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one, Nat.cast_id, ← Finsupp.degree_eq_sum]
      unfold pad
      omega

end Nikodym
