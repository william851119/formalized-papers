import Nikodym.FixedOrderCount
import Nikodym.ProductSize
import Nikodym.BoxReduction
import Nikodym.PlaneMatching
import Nikodym.DigitBoxMatching

/-! From integral trace fibers to fixed-order lower bounds for the product matching maximum. -/

open scoped BigOperators
namespace Nikodym

variable {R K ι : Type*} [CommRing R] [Field K] [Fintype K] [Fintype ι] {h k : ℕ}

/-- The explicit constant in the plane, with the source's stronger two-dimensional exponent. -/
theorem fixed_order_plane (B : Module.Basis ι ℤ R) (σ : Fin h → R →+* ℝ) (red : R →+* K)
    (hc : Fintype.card ι = h) (hh : 0 < h) (P T : ℝ) (hP : 1 ≤ P) (T1 : 1 ≤ T)
    (basisBound : ∀ s j, |σ s (B j)| ≤ P)
    (lift : ∀ z : R, red z = 0 → (∀ s, |σ s z| < 10*h^2*P^2*T) → z = 0)
    (square : ∀ z : R, z ≠ 0 → 1 ≤ traceEval σ (z^2))
    (X Y : Set R) (XS : X ⊆ coeffBox B (Real.sqrt T)) (YS : Y ⊆ coeffBox B T)
    (sphere : ∀ x ∈ X, ∀ x' ∈ X, traceEval σ (x'^2) = traceEval σ (x^2))
    (level : ∀ y ∈ Y, ∀ y' ∈ Y, traceEval σ y' = traceEval σ y)
    (Xcount : ((coeffBox B (Real.sqrt T)).ncard : ℝ) ≤ ((h:ℝ)^3*P^2*T+1)*X.ncard)
    (Ycount : ((coeffBox B T).ncard:ℝ) ≤ (2*(h:ℝ)^2*P*T+1)*Y.ncard) :
    planeConstant h P * T^planeExponent h ≤ (productIM K 2 : ℝ) := by
  have T0 : 0 < T := by linarith
  have matchP := plane_box_matching B σ red hc hh P T hP T1 basisBound lift square X Y XS YS sphere level
  have le := digitProduct_le_productIM red X Y 1 matchP
  have inj := coeffBox_reduction_injective B σ red hc hh P T hP T0 basisBound lift
  have Xsub : X ⊆ coeffBox B T := by
    intro x hx i
    apply (XS hx i).trans
    exact (Real.sqrt_le_left T0.le).mpr (by nlinarith [mul_nonneg T0.le (sub_nonneg.mpr T1)])
  rw [digitProduct_ncard red (inj.mono Xsub) (inj.mono YS), pow_one] at le
  exact (plane_shell_count B hc P T (by linarith) T1 _ _ Xcount Ycount).trans (by exact_mod_cast le)

/-- The explicit mixed-digit bound in ambient dimension k+1. -/
theorem fixed_order_mixed (B : Module.Basis ι ℤ R) (σ : Fin h → R →+* ℝ) (red : R →+* K)
    (hc : Fintype.card ι = h) (hh : 0 < h) (P T : ℝ) (hP : 1 ≤ P)
    (Tlarge : (2:ℝ)^(2^k : ℕ) ≤ T) (basisBound : ∀ s j, |σ s (B j)| ≤ P)
    (lift : ∀ z : R, red z = 0 → (∀ s, |σ s z| < 10*h^2*P^2*T) → z = 0)
    (square : ∀ z : R, z ≠ 0 → 1 ≤ traceEval σ (z^2))
    (X Y : Set R) (XS : X ⊆ digitMap (dyadicRadix T) '' digitDomain B (dyadicRadix T (k:=k)) h P)
    (YS : Y ⊆ coeffBox B T)
    (sphere : ∀ x ∈ X, ∀ x' ∈ X, traceEval σ (x'^2) = traceEval σ (x^2))
    (level : ∀ y ∈ Y, ∀ y' ∈ Y, traceEval σ y' = traceEval σ y)
    (Xcount : (∏ i : Fin k, ((coeffBox B ((dyadicRadix T i:ℝ)/digitScale k h P)).ncard : ℝ)) ≤ (T^2+1)*X.ncard)
    (Ycount : ((coeffBox B T).ncard:ℝ) ≤ (2*(h:ℝ)^2*P*T+1)*Y.ncard) :
    mixedConstant k h P * T^mixedExponent k h ≤ (productIM K (k+1) : ℝ) := by
  obtain ⟨matchP,card⟩ := dyadic_box_matching B σ red hc hh P T hP Tlarge basisBound lift square
    X Y XS YS sphere level
  have le := digitProduct_le_productIM red X Y k matchP
  rw [card] at le
  have T1 : 1 ≤ T := (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)).trans Tlarge
  exact (mixed_shell_count B hc hh k P T (by linarith) T1 _ _ Xcount Ycount).trans (by exact_mod_cast le)

end Nikodym
