import Nikodym.CoefficientBox

/-! Injectivity of reduction on the lattice box at the radius used in §3. -/

namespace Nikodym

variable {R K ι : Type*} [CommRing R] [Field K] [Fintype ι] {h : ℕ}

theorem coeffBox_reduction_injective (B : Module.Basis ι ℤ R) (σ : Fin h → R →+* ℝ) (red : R →+* K)
    (hc : Fintype.card ι = h) (hh : 0 < h) (P T : ℝ) (hP : 1 ≤ P) (Tpos : 0 < T)
    (basisBound : ∀ s j, |σ s (B j)| ≤ P)
    (lift : ∀ z : R, red z = 0 → (∀ s, |σ s z| < 10*h^2*P^2*T) → z = 0) :
    (coeffBox B T).InjOn red := by
  have h1 : 1 ≤ (h:ℝ)*P := one_le_mul_of_one_le_of_one_le (by exact_mod_cast hh) hP
  have h2 : (h:ℝ)*P ≤ ((h:ℝ)*P)^2 := by
    nlinarith [mul_nonneg (by linarith : 0 ≤ (h:ℝ)*P-1) (by linarith : 0 ≤ (h:ℝ)*P)]
  have h3 := mul_le_mul_of_nonneg_right h2 Tpos.le
  intro a ha b hb eq
  apply sub_eq_zero.mp
  apply lift
  · simp [eq]
  · intro s
    rw [map_sub]
    have bs {z : R} (hz : z ∈ coeffBox B T) : |σ s z| ≤ (h:ℝ)*P*T := by
      simpa only [hc] using embedding_bound B (σ s) P T (basisBound s) hz
    have diff := (abs_sub _ _).trans (add_le_add (bs ha) (bs hb))
    nlinarith [show 0 < (h:ℝ)*P*T from mul_pos (by linarith) Tpos]

end Nikodym
