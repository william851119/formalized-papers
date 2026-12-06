import Nikodym.JetInterpolation
import Mathlib.Algebra.MvPolynomial.CommRing

/-! Bounded representatives of simultaneous jets, by division using the grid equations. -/

namespace Nikodym
noncomputable section
open MvPolynomial

variable {K E : Type*} [Field K] [Fintype K] [Field E] [Algebra K E] {d : ℕ}

def gridEquation (E : Type*) [Field E] (q : ℕ) (i : Fin d) : GridPolynomial E d :=
  X i ^ q - X i

private def powers {R : Type*} [CommMonoid R] (v : Fin d → R) (e : Fin d → ℕ) : R :=
  ∏ i, v i ^ e i

private def increment (i : Fin d) (k : ℕ) (j : Fin d) := if i = j then k else 0

private theorem powers_increment {R : Type*} [CommMonoid R] (v : Fin d → R) (e : Fin d → ℕ)
    (i : Fin d) (k : ℕ) : powers v (e + increment i k) = powers v e * v i ^ k := by
  simp only [powers, Pi.add_apply, pow_add, Finset.prod_mul_distrib]
  congr 1
  calc
    (∏ j, v j ^ increment i k j) = ∏ j, if i = j then v j ^ k else 1 := by
      apply Finset.prod_congr rfl
      intro j hj
      by_cases h : i = j <;> simp [increment, h]
    _ = _ := Fintype.prod_ite_eq i _

private theorem sum_increment (e : Fin d → ℕ) (i : Fin d) (k : ℕ) :
    (∑ j, (e + increment i k) j) = (∑ j, e j) + k := by
  simp [increment, Finset.sum_add_distrib]

private theorem powers_degree (v : Fin d → GridPolynomial E d) (e : Fin d → ℕ)
    (D : ℕ) (h : ∀ i, (v i).totalDegree ≤ D) :
    (powers v e).totalDegree ≤ (∑ i, e i) * D := by
  apply (totalDegree_finset_prod Finset.univ _).trans
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (h i))

private theorem equation_powers_mem (p : Fin d → K) (b : Fin d → ℕ) :
    powers (gridEquation E (Fintype.card K)) b ∈ pointIdeal E p ^ (∑ i, b i) := by
  have h (i : Fin d) : gridEquation E (Fintype.card K) i ∈ pointIdeal E p := by
    change eval _ _ = 0
    simp only [gridEquation, map_sub, map_pow, eval_X]
    rw [← map_pow, FiniteField.pow_card, sub_self]
  rw [← Finset.prod_pow_eq_pow_sum]
  exact Ideal.prod_mem_prod fun i _ => Ideal.pow_mem_pow (h i) _

private def HasRepresentative (K : Type*) [Field K] [Algebra K E] (n D : ℕ)
    (f : GridPolynomial E d) : Prop :=
  ∃ g : GridPolynomial E d, g.totalDegree ≤ D ∧ ∀ p : Fin d → K,
    Ideal.Quotient.mk (pointIdeal E p ^ n) g = Ideal.Quotient.mk (pointIdeal E p ^ n) f

omit [Fintype K] in
private theorem HasRepresentative.add {n D : ℕ} {f g : GridPolynomial E d}
    (hf : HasRepresentative K n D f) (hg : HasRepresentative K n D g) :
    HasRepresentative K n D (f + g) := by
  obtain ⟨f', df, ef⟩ := hf
  obtain ⟨g', dg, eg⟩ := hg
  refine ⟨f' + g', (totalDegree_add _ _).trans (max_le df dg), fun p => ?_⟩
  simp [ef, eg]

private theorem grid_monomial_representative (n : ℕ) (e b : Fin d → ℕ) :
    HasRepresentative K n (Fintype.card K * (n - 1) + (Fintype.card K - 1) * d)
      (powers (X : Fin d → GridPolynomial E d) e * powers (gridEquation E (Fintype.card K)) b) := by
  classical
  let q := Fintype.card K
  have hq : 1 < q := Fintype.one_lt_card_iff_nontrivial.mpr inferInstance
  generalize hm : (∑ i, e i) = m
  induction m using Nat.strong_induction_on generalizing e b with
  | h m ih =>
    by_cases hb : n ≤ ∑ i, b i
    · refine ⟨0, by simp, fun p => ?_⟩
      have hmem := Ideal.pow_le_pow_right hb (equation_powers_mem (E := E) p b)
      rw [map_zero, map_mul, Ideal.Quotient.eq_zero_iff_mem.mpr hmem, mul_zero]
    by_cases he : ∀ i, e i < q
    · refine ⟨_, ?_, fun _ => rfl⟩
      apply (totalDegree_mul _ _).trans
      have hx : (powers (X : Fin d → GridPolynomial E d) e).totalDegree ≤ (q-1)*d := by
        have H := powers_degree (X : Fin d → GridPolynomial E d) e 1 (by simp)
        have hs : (∑ i, e i) ≤ ∑ _ : Fin d, (q-1) := Finset.sum_le_sum fun i _ => by have := he i; omega
        simp only [Nat.mul_one] at H
        simpa [Nat.mul_comm] using H.trans hs
      have hz (i : Fin d) : (gridEquation E q i).totalDegree ≤ q := by
        exact (totalDegree_sub _ _).trans (by simp [Nat.le_of_lt hq])
      have H := (powers_degree (gridEquation E q) b q hz).trans
        (Nat.mul_le_mul_right q (show (∑ i, b i) ≤ n - 1 by omega))
      simpa only [Nat.mul_comm (n-1) q, Nat.add_comm ((q-1)*d)] using Nat.add_le_add hx H
    push_neg at he
    obtain ⟨i, hi⟩ := he
    let a := fun j => e j - increment i q j
    have hae : e = a + increment i q := by
      funext j
      by_cases hij : i = j
      · subst j
        simp [a, increment, Nat.sub_add_cancel hi]
      · simp [a, increment, hij]
    have hma : (∑ j, a j) + q = m := by simpa only [hae, sum_increment] using hm
    have h₁ := ih (∑ j, (a + increment i 1) j) (by rw [sum_increment]; omega)
      (a + increment i 1) b rfl
    have h₂ := ih (∑ j, a j) (by omega) a (b + increment i 1) rfl
    have H := h₁.add h₂
    convert H using 1
    rw [hae, powers_increment, powers_increment, powers_increment, pow_one, pow_one]
    unfold gridEquation
    ring

/-- Every tuple of jets of order n on the grid has a representative of the source degree. -/
theorem bounded_jet_interpolation (n : ℕ) (a : ∀ p : Fin d → K,
    GridPolynomial E d ⧸ (pointIdeal E p ^ n)) :
    ∃ g : GridPolynomial E d, g.totalDegree ≤ Fintype.card K * (n - 1) +
      (Fintype.card K - 1) * d ∧ ∀ p, Ideal.Quotient.mk (pointIdeal E p ^ n) g = a p := by
  obtain ⟨f, hf⟩ := unrestricted_jet_interpolation n a
  suffices H : HasRepresentative K n _ f by
    obtain ⟨g, dg, eg⟩ := H
    exact ⟨g, dg, fun p => (eg p).trans (hf p)⟩
  clear hf
  induction f using MvPolynomial.induction_on' with
  | add f g hf hg => exact hf.add hg
  | monomial m c =>
    obtain ⟨g, dg, eg⟩ := grid_monomial_representative (K := K) (E := E) n (fun i => m i) 0
    refine ⟨C c * g, (totalDegree_mul _ _).trans (by simpa using dg), fun p => ?_⟩
    rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), map_mul, map_mul, eg p]
    simp [powers]

end

end Nikodym
