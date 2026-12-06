import Nikodym.CoefficientBox
import Nikodym.DigitBoxes
import Mathlib.Data.Real.Sqrt

/-! Integral trace levels used for both constructions in §3. -/

open scoped BigOperators

namespace Nikodym

variable {R : Type*} {h : ℕ}

/-- An integral nonnegative observable bounded by D takes at most ⌊D⌋+1 values. -/
theorem nonnegative_shell (S : Set R) (hs : S.Finite) (f : R → ℤ)
    (D : ℝ) (hD : 0 ≤ D) (hf : ∀ x ∈ S, 0 ≤ f x ∧ (f x : ℝ) ≤ D) :
    ∃ c : ℤ, (S.ncard : ℝ) ≤ (D+1)*((S ∩ f ⁻¹' {c}).ncard : ℝ) := by
  have hn := Int.floor_nonneg.mpr hD
  obtain ⟨c,_,hc⟩ := large_integer_fiber S hs f 0 ⌊D⌋ hn
    (fun x hx ↦ ⟨(hf x hx).1, Int.le_floor.mpr (hf x hx).2⟩)
  refine ⟨c, ?_⟩
  have upper : (((⌊D⌋+1-0).toNat : ℕ) : ℝ) ≤ D+1 := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega : 0 ≤ ⌊D⌋+1-0)]
    push_cast
    linarith [Int.floor_le D]
  calc
    _ ≤ (((⌊D⌋+1-0).toNat : ℕ) : ℝ) * ((S ∩ f ⁻¹' {c}).ncard : ℝ) := by exact_mod_cast hc
    _ ≤ _ := mul_le_mul_of_nonneg_right upper (Nat.cast_nonneg _)

/-- The signed linear trace takes at most 2⌊D⌋+1 values. -/
theorem signed_shell (S : Set R) (hs : S.Finite) (f : R → ℤ)
    (D : ℝ) (hD : 0 ≤ D) (hf : ∀ x ∈ S, |(f x : ℝ)| ≤ D) :
    ∃ c : ℤ, (S.ncard : ℝ) ≤ (2*D+1)*((S ∩ f ⁻¹' {c}).ncard : ℝ) := by
  have hn := Int.floor_nonneg.mpr hD
  obtain ⟨c,_,hc⟩ := large_integer_fiber S hs f (-⌊D⌋) ⌊D⌋ (by omega) (by
    intro x hx
    have b := abs_le.mp (hf x hx)
    have neg : -f x ≤ ⌊D⌋ := Int.le_floor.mpr (by push_cast; linarith)
    exact ⟨by omega, Int.le_floor.mpr b.2⟩)
  refine ⟨c, ?_⟩
  have upper : (((⌊D⌋+1- -⌊D⌋).toNat : ℕ) : ℝ) ≤ 2*D+1 := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega : 0 ≤ ⌊D⌋+1- -⌊D⌋)]
    push_cast
    linarith [Int.floor_le D]
  calc
    _ ≤ (((⌊D⌋+1- -⌊D⌋).toNat : ℕ) : ℝ) * ((S ∩ f ⁻¹' {c}).ncard : ℝ) := by exact_mod_cast hc
    _ ≤ _ := mul_le_mul_of_nonneg_right upper (Nat.cast_nonneg _)

variable [CommRing R]

theorem square_shell (σ : Fin h → R →+* ℝ) (tr : R → ℤ)
    (integral : ∀ x, (tr x : ℝ) = traceEval σ x) (S : Set R) (hs : S.Finite)
    (A : ℝ) (bound : ∀ x ∈ S, ∀ i, |σ i x| ≤ A) :
    ∃ X ⊆ S, (∀ x ∈ X, ∀ y ∈ X, traceEval σ (x^2) = traceEval σ (y^2)) ∧
      (S.ncard : ℝ) ≤ ((h:ℝ)*A^2+1)*(X.ncard : ℝ) := by
  let f (x : R) := tr (x^2)
  obtain ⟨c,hc⟩ := nonnegative_shell S hs f ((h:ℝ)*A^2) (by positivity) (by
    intro x hx
    have obs : (f x : ℝ) = ∑ i, (σ i x)^2 := by simp [f, integral, traceEval]
    constructor
    · have : 0 ≤ (f x : ℝ) := by rw [obs]; exact Finset.sum_nonneg (fun i _ ↦ sq_nonneg _)
      exact_mod_cast this
    · rw [obs]
      calc
        _ ≤ ∑ _i : Fin h, A^2 := Finset.sum_le_sum (fun i _ ↦ by
          simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (bound x hx i) 2)
        _ = _ := by simp)
  refine ⟨S ∩ f ⁻¹' {c}, Set.inter_subset_left, ?_, hc⟩
  intro x hx y hy
  rw [← integral, ← integral]
  exact_mod_cast ((show f x = c from hx.2).trans (show f y = c from hy.2).symm)

theorem trace_shell (σ : Fin h → R →+* ℝ) (tr : R → ℤ)
    (integral : ∀ x, (tr x : ℝ) = traceEval σ x) (S : Set R) (hs : S.Finite)
    (A : ℝ) (hA : 0 ≤ A) (bound : ∀ x ∈ S, ∀ i, |σ i x| ≤ A) :
    ∃ Y ⊆ S, (∀ y ∈ Y, ∀ z ∈ Y, traceEval σ y = traceEval σ z) ∧
      (S.ncard : ℝ) ≤ (2*((h:ℝ)*A)+1)*(Y.ncard : ℝ) := by
  obtain ⟨c,hc⟩ := signed_shell S hs tr ((h:ℝ)*A) (by positivity) (by
    intro x hx
    rw [integral, traceEval]
    calc
      _ ≤ ∑ i, |σ i x| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin h, A := Finset.sum_le_sum (fun i _ ↦ bound x hx i)
      _ = _ := by simp)
  refine ⟨S ∩ tr ⁻¹' {c}, Set.inter_subset_left, ?_, hc⟩
  intro y hy z hz
  rw [← integral, ← integral]
  exact_mod_cast ((show tr y = c from hy.2).trans (show tr z = c from hz.2).symm)

variable {ι : Type*} [Fintype ι]

theorem box_trace_shell (B : Module.Basis ι ℤ R) (σ : Fin h → R →+* ℝ) (tr : R → ℤ)
    (integral : ∀ x, (tr x : ℝ) = traceEval σ x) (hc : Fintype.card ι = h)
    (P T : ℝ) (hP : 0 ≤ P) (hT : 0 ≤ T) (hb : ∀ s j, |σ s (B j)| ≤ P) :
    ∃ Y ⊆ coeffBox B T, (∀ y ∈ Y, ∀ z ∈ Y, traceEval σ y = traceEval σ z) ∧
      ((coeffBox B T).ncard : ℝ) ≤ (2*(h:ℝ)^2*P*T+1)*(Y.ncard : ℝ) := by
  obtain ⟨Y, hy, level, count⟩ := trace_shell σ tr integral _ (coeffBox_finite B T)
    ((h:ℝ)*P*T) (by positivity) (fun x hx i ↦ by
      simpa only [hc] using embedding_bound B (σ i) P T (hb i) hx)
  exact ⟨Y,hy,level,by convert count using 1; ring⟩

theorem plane_square_shell (B : Module.Basis ι ℤ R) (σ : Fin h → R →+* ℝ) (tr : R → ℤ)
    (integral : ∀ x, (tr x : ℝ) = traceEval σ x) (hc : Fintype.card ι = h)
    (P T : ℝ) (hT : 0 ≤ T) (hb : ∀ s j, |σ s (B j)| ≤ P) :
    ∃ X ⊆ coeffBox B (Real.sqrt T), (∀ x ∈ X, ∀ y ∈ X, traceEval σ (x^2) = traceEval σ (y^2)) ∧
      ((coeffBox B (Real.sqrt T)).ncard : ℝ) ≤ ((h:ℝ)^3*P^2*T+1)*(X.ncard : ℝ) := by
  obtain ⟨X,hx,level,count⟩ := square_shell σ tr integral _ (coeffBox_finite B (Real.sqrt T))
    ((h:ℝ)*P*Real.sqrt T) (fun x hx i ↦ by
      simpa only [hc] using embedding_bound B (σ i) P _ (hb i) hx)
  rw [mul_pow, Real.sq_sqrt hT] at count
  exact ⟨X,hx,level,by convert count using 1; ring⟩

theorem digit_square_shell (B : Module.Basis ι ℤ R) (σ : Fin h → R →+* ℝ) (tr : R → ℤ)
    (integral : ∀ x, (tr x : ℝ) = traceEval σ x) (hc : Fintype.card ι = h)
    (hh : 0 < h) {k : ℕ} (rad : Fin k → ℕ) (hr : ∀ i, 2 ≤ rad i)
    (P T : ℝ) (hP : 1 ≤ P) (hT : 0 ≤ T) (hb : ∀ s j, |σ s (B j)| ≤ P)
    (cap : ∀ i, (rad i:ℝ)*(rad i*digitWeight rad i : ℕ) ≤ T) :
    ∃ X ⊆ digitMap rad '' digitDomain B rad h P,
      (∀ x ∈ X, ∀ y ∈ X, traceEval σ (x^2) = traceEval σ (y^2)) ∧
      (∏ i, ((coeffBox B ((rad i:ℝ)/(4*((k:ℝ)+1)*h^2*P))).ncard : ℝ)) ≤
        (T^2+1)*(X.ncard : ℝ) := by
  have hp : 0 < P := by linarith
  have h1 : (1:ℝ) ≤ h := by exact_mod_cast hh
  have hpos : (0:ℝ) < h := by linarith
  let S := digitMap rad '' digitDomain B rad h P
  have bound (x : R) (hx : x ∈ S) (i : Fin h) : |σ i x| ≤ T/(4*h) := by
    have b := digitImage_in_box B rad (fun j ↦ by have := hr j; omega) hh P T hp hT cap hx
    have e := embedding_bound B (σ i) P _ (hb i) b
    rw [hc] at e
    exact e.trans_eq (by field_simp)
  obtain ⟨X,hx,level,count⟩ := square_shell σ tr integral S ((digitDomain_finite B rad h P).image _)
    (T/(4*h)) bound
  have eq : (S.ncard : ℝ) = _ := congrArg (Nat.cast : ℕ → ℝ) (digitImage_ncard B rad hr hh P hP)
  push_cast at eq
  have small : (h:ℝ)*(T/(4*h))^2 ≤ T^2 := by
    rw [div_pow, ← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg (sq_nonneg T) (mul_nonneg (by linarith : 0 ≤ (16:ℝ)*h-1) hpos.le)]
  rw [← eq]
  exact ⟨X,hx,level,count.trans (mul_le_mul_of_nonneg_right (add_le_add small le_rfl) (Nat.cast_nonneg _))⟩

end Nikodym
