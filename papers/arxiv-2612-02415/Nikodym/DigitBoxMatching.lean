import Nikodym.DigitBoxes

/-! The product matching and its exact cardinality for the boxes and mod-q scale of §3. -/

namespace Nikodym

variable {R K ι : Type*} [CommRing R] [Field K] [Fintype ι] {h k : ℕ}

/-- Choose the prescribed digit radii and reduce the two trace fibers. The line incidences
and the number of distinct reduced points are both part of the conclusion. -/
theorem dyadic_box_matching (B : Module.Basis ι ℤ R) (σ : Fin h → R →+* ℝ) (red : R →+* K)
    (hc : Fintype.card ι = h) (hh : 0 < h) (P T : ℝ) (hP : 1 ≤ P)
    (Tlarge : (2:ℝ)^(2^k : ℕ) ≤ T) (basisBound : ∀ s j, |σ s (B j)| ≤ P)
    (lift : ∀ z : R, red z = 0 → (∀ s, |σ s z| < 10*h^2*P^2*T) → z = 0)
    (square : ∀ z : R, z ≠ 0 → 1 ≤ traceEval σ (z^2))
    (X Y : Set R) (XS : X ⊆ digitMap (dyadicRadix T) '' digitDomain B (dyadicRadix T (k:=k)) h P)
    (YS : Y ⊆ coeffBox B T)
    (sphere : ∀ x ∈ X, ∀ x' ∈ X, traceEval σ (x'^2) = traceEval σ (x^2))
    (level : ∀ y ∈ Y, ∀ y' ∈ Y, traceEval σ y' = traceEval σ y) :
    IsInducedMatching (digitProduct red X Y k) ∧
      (digitProduct red X Y k).ncard = X.ncard * Y.ncard^k := by
  let rad := dyadicRadix T (k:=k)
  have T1 : 1 ≤ T := (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)).trans Tlarge
  have Tpos : 0 < T := by linarith
  have hreal : (1:ℝ) ≤ h := by exact_mod_cast hh
  have hpos : (0:ℝ) < h := by linarith
  have Ppos : 0 < P := by linarith
  have hp1 : 1 ≤ (h:ℝ)*P := one_le_mul_of_one_le_of_one_le hreal hP
  have hp2 : (h:ℝ)*P ≤ ((h:ℝ)*P)^2 := by nlinarith [mul_nonneg (by linarith : 0 ≤ (h:ℝ)*P-1) (by positivity : 0 ≤ (h:ℝ)*P)]
  have hpT : T ≤ (h:ℝ)*P*T := le_mul_of_one_le_left Tpos.le hp1
  have hpT2 := mul_le_mul_of_nonneg_right hp2 Tpos.le
  have rr (i : Fin k) : 0 < rad i := lt_of_lt_of_le (by decide : 0 < 2) (dyadicRadix_large T k Tlarge i)
  have cap (i : Fin k) : (rad i:ℝ)*(rad i*digitWeight rad i : ℕ) ≤ T := dyadicRadix_cap T Tpos i
  have den : (1:ℝ) ≤ 8*((k:ℝ)+1)*h^2 := by
    apply one_le_mul_of_one_le_of_one_le _ (one_le_pow₀ hreal)
    apply one_le_mul_of_one_le_of_one_le (by norm_num)
    linarith [Nat.cast_nonneg (α:=ℝ) k]
  have room : 2*((h:ℝ)*P*T) + T/(8*((k:ℝ)+1)*h^2) < 10*h^2*P^2*T := by
    have frac := div_le_self Tpos.le den
    nlinarith [show 0 < (h:ℝ)*P*T by positivity]
  have ybound (y : R) (hy : y ∈ coeffBox B T) (s : Fin h) : |σ s y| ≤ (h:ℝ)*P*T := by
    simpa only [hc] using embedding_bound B (σ s) P T (basisBound s) hy
  constructor
  · apply digit_product_matching σ red rad hh rr (dyadicRadix_mono T T1 k) T ((h:ℝ)*P*T)
      (10*h^2*P^2*T) cap room lift square X Y _ (fun y hy ↦ ybound y (YS hy)) sphere level
    intro x hx
    obtain ⟨w,hw,wx⟩ := XS hx
    refine ⟨w,wx,fun s j ↦ ?_⟩
    have b := embedding_bound B (σ s) P _ (basisBound s) (hw j (Set.mem_univ _))
    rw [hc] at b
    apply b.trans_eq
    field_simp
    ring
  · have subsetX : X ⊆ coeffBox B T := by
      intro x hx j
      have small := digitImage_in_box B rad rr hh P T Ppos Tpos.le cap (XS hx) j
      apply small.trans (div_le_self Tpos.le _)
      exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hreal)) hP
    have injective : Set.InjOn red (coeffBox B T) := by
      intro a ha b hb eq
      apply sub_eq_zero.mp
      apply lift
      · simp [eq]
      · intro s
        rw [map_sub]
        have sum := (abs_sub _ _).trans (add_le_add (ybound a ha s) (ybound b hb s))
        nlinarith [show 0 ≤ T/(8*((k:ℝ)+1)*h^2) by positivity]
    exact digitProduct_ncard red (injective.mono subsetX) (injective.mono YS) k

end Nikodym
