import Std

/-! An arithmetic step toward an alternative proof of Theorem 1.1.
For a blue edge xy the intended endpoint weights are M / bₓ and M / bᵧ,
where M is a common multiple of the positive blue degrees. Both endpoints
of a blue edge have positive degree. All calculations below are integral. -/

namespace Rainbow.Counting

private theorem square_nonneg (x : Int) : 0 ≤ x*x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)

private theorem sum_squared_deviations (a : Int) (xs : List Int) :
    0 ≤ (xs.length : Int)*a^2 - 2*a*xs.sum + (xs.map (· ^ 2)).sum := by
  induction xs with
  | nil => simp
  | cons b bs ih =>
    have sq := square_nonneg (a-b)
    simp only [List.length_cons, Int.natCast_add, Int.cast_ofNat_Int,
      List.map_cons, List.sum_cons]
    grind

/-- Discrete Cauchy–Schwarz for the constant sequence 1, including the empty list. -/
theorem sum_sq_le_length_mul (xs : List Int) :
    xs.sum^2 ≤ (xs.length : Int) * (xs.map (· ^ 2)).sum := by
  induction xs with
  | nil => simp
  | cons a as ih =>
    have dev := sum_squared_deviations a as
    simp only [List.length_cons, Int.natCast_add, Int.cast_ofNat_Int,
      List.map_cons, List.sum_cons]
    grind

universe u
variable {V : Type u}

/-- The contribution of one blue edge to the sum of scaled rooted triangle counts. -/
def load (t : V → Nat) (w : V → Int) (e : V × V) : Int :=
  w e.1 * (t e.1 : Int) + w e.2 * (t e.2 : Int)

/-- Regrouping these terms by endpoint recovers the weighted local counts of Sₓ. -/
def localTerms (t : V → Nat) (w : V → Int) (e : V × V) : Int :=
  ((t e.1 : Int) + t e.2) * (w e.1 ^ 2 * t e.1 + w e.2 ^ 2 * t e.2)

private theorem load_sq_le (t : V → Nat) (w : V → Int) (e : V × V) :
    (load t w e)^2 ≤ localTerms t w e := by
  have h := Int.mul_nonneg (Int.mul_nonneg (Int.natCast_nonneg (t e.1))
    (Int.natCast_nonneg (t e.2))) (square_nonneg (w e.1 - w e.2))
  unfold load localTerms
  grind

/-- The square of the sum of edge loads is bounded by the number of edges times
the sum of local terms. Each list entry represents a single unoriented blue edge
in the intended application; the formula also allows any finite list and weights. -/
theorem weighted_edge_bound (edges : List (V × V)) (t : V → Nat) (w : V → Int) :
    (edges.map (load t w)).sum ^ 2 ≤ (edges.length : Int) * (edges.map (localTerms t w)).sum := by
  have h : ((edges.map (load t w)).map (· ^ 2)).sum ≤ (edges.map (localTerms t w)).sum := by
    induction edges with
    | nil => simp
    | cons e es ih =>
      simp only [List.map_cons, List.sum_cons]
      exact Int.add_le_add (load_sq_le t w e) ih
  have cauchy := sum_sq_le_length_mul (edges.map (load t w))
  rw [List.length_map] at cauchy
  exact Int.le_trans cauchy (Int.mul_le_mul_of_nonneg_left h (Int.natCast_nonneg edges.length))

end Rainbow.Counting
