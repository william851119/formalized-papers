import Nikodym.DigitBounds

/-! The congruences for an incident pair force equality of its digit vectors. -/

open scoped BigOperators
namespace Nikodym

variable {R K : Type*} [CommRing R] [CommRing K] {k h : ℕ}

/-- The paper's bound on α_j = y'_j − y_j − w_j (x'−x) for every j at or before
the first differing digit. Here Y bounds the real embeddings of the y-coordinates. -/
theorem incidence_error_bound (σ : R →+* ℝ) (rad : Fin k → ℕ) (hr : ∀ i, 0 < rad i)
    (mono : Monotone rad) (T Y : ℝ)
    (cap : ∀ i, (rad i:ℝ) * (rad i * digitWeight rad i : ℕ) ≤ T)
    (w w' : Fin k → R) (hh : 0 < h) (i : Fin k) (same : ∀ t < i, w t = w' t)
    (hw : ∀ j, |σ (w j)| ≤ (rad j:ℝ)/(4*((k:ℝ)+1)*h))
    (hw' : ∀ j, |σ (w' j)| ≤ (rad j:ℝ)/(4*((k:ℝ)+1)*h))
    (j : Fin k) (hj : j ≤ i) (y y' : R) (hy : |σ y| ≤ Y) (hy' : |σ y'| ≤ Y) :
    |σ (y'-y-w j*(digitMap rad w'-digitMap rad w))| ≤ 2*Y + T/(8*((k:ℝ)+1)*h^2) := by
  have hh' : (0:ℝ) < h := by exact_mod_cast hh
  have diff := delta_conjugate_bound σ rad hr w w' hh i same hw hw'
  have hprod := mul_le_mul (hw j) diff (abs_nonneg _) (show 0 ≤ (rad j:ℝ)/(4*((k:ℝ)+1)*h) by positivity)
  have hrad : (rad j:ℝ)*(rad i * digitWeight rad i : ℕ) ≤ T :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (mono hj)) (Nat.cast_nonneg _)).trans (cap i)
  have frac : ((rad j:ℝ)/(4*((k:ℝ)+1)*h)) * ((rad i * digitWeight rad i : ℕ)/(2*(h:ℝ))) ≤
      T/(8*((k:ℝ)+1)*h^2) := by
    rw [div_mul_div_comm, show 4*((k:ℝ)+1)*h*(2*h) = 8*((k:ℝ)+1)*h^2 by ring]
    exact div_le_div_of_nonneg_right hrad (by positivity)
  rw [map_sub, map_sub, map_mul]
  exact (abs_sub _ _).trans ((add_le_add ((abs_sub _ _).trans (add_le_add hy' hy))
    (by simpa [abs_mul] using hprod.trans frac)).trans_eq (by ring))

private theorem prefix_trace_zero (σ : Fin h → R →+* ℝ) (rad : Fin k → ℕ) (w : Fin k → R) (δ : R)
    (i : Fin k) (hzero : ∀ j < i, traceEval σ (w j * δ) = 0) :
    traceEval σ (digitPart rad w (· < i) * δ) = 0 := by
  rw [digitPart, Finset.sum_mul]
  have sum_trace (f : Fin k → R) : traceEval σ (∑ j, f j) = ∑ j, traceEval σ (f j) := by
    simp only [traceEval, map_sum, Finset.sum_comm (s := (Finset.univ : Finset (Fin h))) (t := (Finset.univ : Finset (Fin k)))]
  rw [sum_trace]
  apply Finset.sum_eq_zero
  intro j _
  by_cases hj : j < i
  · rw [if_pos hj, smul_mul_assoc, traceEval_nsmul, hzero j hj, smul_zero]
  · simp [hj, traceEval]

/-- Equality of every digit follows from the reduced line-incidence equations for points
in fixed trace-square and trace fibers. -/
theorem digits_eq_of_incidence (σ : Fin h → R →+* ℝ) (red : R →+* K) (rad : Fin k → ℕ)
    (hh : 0 < h) (hr : ∀ i, 0 < rad i) (mono : Monotone rad) (T Y wrap : ℝ)
    (cap : ∀ i, (rad i:ℝ) * (rad i * digitWeight rad i : ℕ) ≤ T)
    (room : 2*Y + T/(8*((k:ℝ)+1)*h^2) < wrap)
    (lift : ∀ z : R, red z = 0 → (∀ s, |σ s z| < wrap) → z = 0)
    (square : ∀ z : R, z ≠ 0 → 1 ≤ traceEval σ (z^2))
    (w w' y y' : Fin k → R)
    (hw : ∀ s j, |σ s (w j)| ≤ (rad j:ℝ)/(4*((k:ℝ)+1)*h))
    (hw' : ∀ s j, |σ s (w' j)| ≤ (rad j:ℝ)/(4*((k:ℝ)+1)*h))
    (hy : ∀ s j, |σ s (y j)| ≤ Y) (hy' : ∀ s j, |σ s (y' j)| ≤ Y)
    (sphere : traceEval σ ((digitMap rad w')^2) = traceEval σ ((digitMap rad w)^2))
    (levels : ∀ i, traceEval σ (y' i) = traceEval σ (y i))
    (hit : ∀ i, red (y' i) - red (y i) = red (w i) * (red (digitMap rad w') - red (digitMap rad w))) :
    w = w' := by
  funext i
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    have hslope (j : Fin k) (hj : j ≤ i) :
        traceEval σ (w j * (digitMap rad w'-digitMap rad w)) = 0 := by
      have eq : y' j-y j-w j*(digitMap rad w'-digitMap rad w) = 0 := by
        apply lift
        · simp [hit j]
        · intro s
          exact (incidence_error_bound (σ s) rad hr mono T Y cap w w' hh i ih (hw s) (hw' s)
            j hj (y j) (y' j) (hy s j) (hy' s j)).trans_lt room
      rw [← sub_eq_zero.mp eq, traceEval_sub, levels, sub_self]
    have hpre := prefix_trace_zero σ rad w (digitMap rad w'-digitMap rad w) i (fun j hj ↦ hslope j hj.le)
    have hz := leading_trace_identity σ (digitWeight rad i) _ _ _ _ _ _ _ (digitMap_split_at rad w i)
      ((digitMap_split_at rad w' i).trans (by rw [prefix_eq_of_eq_before rad w w' i ih]))
      sphere hpre (hslope i le_rfl)
    have tail (v : Fin k → R) (bound : ∀ s j, |σ s (v j)| ≤ (rad j:ℝ)/(4*((k:ℝ)+1)*h)) (s : Fin h) :=
      digitPart_bound (σ s) rad v hh (bound s) (i < ·) (digitWeight rad i)
        (fun j hj ↦ inclusive_weight_le_tail rad hr hj)
    exact (sub_eq_zero.mp (trace_separation σ hh square _ (digitWeight_pos rad hr i) _ _ _ (tail w hw)
      (tail w' hw') hz)).symm

end Nikodym
