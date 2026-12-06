import Rainbow.LocalCount
import Rainbow.Incidence
import Rainbow.TriangleCount
import Rainbow.FiniteSupport
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace Rainbow.Counting

open scoped Classical BigOperators

variable {V : Type u} [Fintype V]

/-- A common denominator for the reciprocal positive blue degrees.
Every neighborhood embeds in the vertex type. -/
private theorem degree_dvd_factorial (g : Graph V) (x : V) (c : Color)
    (h : 0 < degree g x c) : degree g x c ∣ (Fintype.card V).factorial := by
  apply Nat.dvd_factorial h
  rw [degree, ← Nat.card_eq_fintype_card]
  exact Nat.card_le_card_of_injective Subtype.val Subtype.val_injective

/-- Finite-vertex form of Theorem 1.1. Every count on both sides is an
unordered set count. The proof sums the finite cardinality consequence of
Lemma 2.1 with reciprocal blue-degree weights, clearing denominators in ℤ. -/
theorem rainbow_triangle_bound_finite (g : Graph V) :
    Nat.card (UnorderedTriangles g) ^ 2 ≤
      2 * Nat.card (Edges g .red) * Nat.card (Edges g .green) * Nat.card (Edges g .blue) := by
  classical
  let t := rootedCount g
  let b := fun x => degree g x .blue
  let d := fun x => degree g x .green
  let r : Int := Nat.card (Edges g .red)
  let m := (Fintype.card V).factorial
  let w := fun x => ((m / b x : Nat) : Int)
  have hm : (0 : Int) < m := by exact_mod_cast Nat.factorial_pos _
  have norm (x : V) (hx : b x ≠ 0) : w x * b x = (m : Int) := by
    dsimp only [w, b, m]
    exact_mod_cast Nat.div_mul_cancel (degree_dvd_factorial g x .blue (Nat.pos_of_ne_zero hx))
  have load_vertex (x : V) : (b x : Int) * (w x * t x) = (m : Int) * t x := by
    by_cases hx : b x = 0
    · have ht : t x = 0 := rooted_eq_zero_of_blueDegree_eq_zero g x hx
      simp [ht]
    · have := norm x hx
      grind
  have local_vertex (x : V) :
      w x ^ 2 * (t x : Int) * (∑ y : Neighbors g x .blue, ((t x : Int) + t y.val)) ≤
        (m : Int)^2 * r * d x := by
    by_cases hx : b x = 0
    · have ht : t x = 0 := rooted_eq_zero_of_blueDegree_eq_zero g x hx
      simp only [ht, Int.natCast_zero, mul_zero, zero_mul]
      exact Int.mul_nonneg (Int.mul_nonneg (sq_nonneg _) (Int.natCast_nonneg _)) (Int.natCast_nonneg _)
    · have hlocal : (t x : Int) * (∑ y : Neighbors g x .blue, ((t x : Int) + t y.val)) ≤
          (d x : Int) * (b x * (b x * r)) := by
        dsimp only [r, t, b, d]
        exact_mod_cast local_count_bound g x
      have hh := Int.mul_le_mul_of_nonneg_left hlocal (sq_nonneg (w x))
      rw [mul_assoc]
      apply hh.trans_eq
      calc
        _ = (w x * b x)^2 * r * d x := by ring
        _ = _ := by rw [norm x hx]
  let E := Edges g .blue
  let ends : E → V × V := edgeEnds
  have he := weighted_edge_bound ((Finset.univ : Finset E).toList.map ends) t w
  have energy : (∑ e : E, load t w (ends e))^2 ≤
      (Nat.card E : Int) * (∑ e : E, localTerms t w (ends e)) := by
    simpa only [List.map_map, Function.comp_def, Finset.sum_map_toList, List.length_map,
      Finset.length_toList, Finset.card_univ, Nat.card_eq_fintype_card] using he
  have mass : (∑ e : E, load t w (ends e)) = (m : Int) * Nat.card (UnorderedTriangles g) := by
    rw [sum_load_eq_sum_degrees]
    have h := sum_rooted_eq_triangles g
    have hs : (∑ x : V, (t x : Int)) = Nat.card (UnorderedTriangles g) := by exact_mod_cast h
    rw [← hs, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun x _ => load_vertex x)
  have upper : (∑ e : E, localTerms t w (ends e)) ≤
      (m : Int)^2 * r * (2 * Nat.card (Edges g .green)) := by
    rw [sum_localTerms_eq_sum_neighbors]
    calc
      _ ≤ ∑ x : V, (m : Int)^2 * r * d x := Finset.sum_le_sum (fun x _ => local_vertex x)
      _ = _ := by
        rw [← Finset.mul_sum]
        congr 1
        exact_mod_cast degree_sum g .green
  rw [mass] at energy
  have h := energy.trans (Int.mul_le_mul_of_nonneg_left upper (Int.natCast_nonneg _))
  have cancel : (m : Int)^2 * (Nat.card (UnorderedTriangles g) : Int)^2 ≤
      (m : Int)^2 * (2 * r * Nat.card (Edges g .green) * Nat.card E) := by
    calc
      _ = ((m : Int) * Nat.card (UnorderedTriangles g))^2 := by ring
      _ ≤ _ := h
      _ = _ := by ring
  have hm2 : (0 : Int) < (m : Int)^2 := by simpa only [sq] using Int.mul_pos hm hm
  have final := Int.le_of_mul_le_mul_left cancel hm2
  dsimp only [r, E] at final
  exact_mod_cast final

/-- Chao–Yu, Theorem 1.1. The numbers of red, green and blue edges count
unordered pairs, and T counts unordered rainbow triangles. Finiteness of the
three edge classes suffices even when the graph has infinitely many isolated vertices. -/
theorem rainbow_triangle_bound {W : Type u} (g : Graph W)
    [Finite (Edges g .red)] [Finite (Edges g .green)] [Finite (Edges g .blue)] :
    Nat.card (UnorderedTriangles g) ^ 2 ≤
      2 * Nat.card (Edges g .red) * Nat.card (Edges g .green) * Nat.card (Edges g .blue) :=
  bound_of_finite_color_classes (fun _ _ h => rainbow_triangle_bound_finite h) g

end Rainbow.Counting
