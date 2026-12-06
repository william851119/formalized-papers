import Nikodym.Transversal
import Nikodym.OrderLower

/-! The two-sided degree estimate for each digit transversal in §3.4. -/

namespace Nikodym
noncomputable section

variable {ι R K : Type*} [Fintype ι] [CommRing R] [Field K] [Fintype K]
variable (E : Type*) [Field E] [Algebra K E] {k : ℕ}

def digitSlopes (B : Module.Basis ι ℤ R) (T C : ℝ) (i : Fin k) : Finset R :=
  (coeffBox_finite B ((dyadicRadix T i:ℝ)/C)).toFinset

/-- Every completed line with the digit direction assigned in the construction
satisfies all the transversal equations simultaneously. -/
theorem digit_transversals_on_line (B : Module.Basis ι ℤ R) (red : R →+* K)
    (h : ℕ) (P T : ℝ) (w : Fin k → R) (hw : w ∈ digitDomain B (dyadicRadix T) h P)
    (p : Point K (k+1)) (i : Fin k) :
    lineRestriction (liftPoint E p) (liftPoint E (Fin.cons 1 fun j ↦ red (w j)))
      (slopeTransversal E (digitSlopes B T (digitScale k h P) i) red i) = 0 := by
  apply slopeTransversal_on_line _ _ _ _ _ (w i)
  · exact Set.Finite.mem_toFinset _ |>.mpr (hw i (Set.mem_univ _))
  · simp

private theorem radix_volume (B : Module.Basis ι ℤ R) (T C : ℝ) (hT : 1 ≤ T) (hC : 0 < C) (i : Fin k) :
    (T^digitExponent i / (2*C))^(Fintype.card ι) ≤ ((digitSlopes B T C i).card:ℝ) ∧
    ((digitSlopes B T C i).card:ℝ) ≤ ((2/C+1)*T^digitExponent i)^(Fintype.card ι) := by
  let u := T^digitExponent i
  have u1 : 1 ≤ u := Real.one_le_rpow hT (by unfold digitExponent; positivity)
  have uf : (1:ℕ) ≤ ⌊u⌋₊ := Nat.le_floor (by simpa using u1)
  have f1 : (1:ℝ) ≤ ⌊u⌋₊ := by exact_mod_cast uf
  have half : u/2 ≤ (dyadicRadix T i:ℝ) := by
    change u/2 ≤ (⌊u⌋₊:ℝ)
    linarith [Nat.lt_floor_add_one u]
  have high : (dyadicRadix T i:ℝ) ≤ u := Nat.floor_le (by linarith)
  have eq : (digitSlopes B T C i).card = (coeffBox B ((dyadicRadix T i:ℝ)/C)).ncard :=
    (Set.ncard_eq_toFinset_card _ (coeffBox_finite B _)).symm
  rw [eq]
  constructor
  · apply le_trans _ (coeffBox_volume_lower B _ (by positivity))
    apply pow_le_pow_left₀ (by positivity)
    apply (div_le_div_of_nonneg_right half hC.le).trans_eq'
    ring
  · rw [card_coeffBox B _ (by positivity)]
    push_cast
    apply pow_le_pow_left₀ (by positivity)
    have flo := Nat.floor_le (show 0 ≤ (dyadicRadix T i:ℝ)/C by positivity)
    have div := div_le_div_of_nonneg_right high hC.le
    change _ ≤ (2/C+1)*u
    rw [add_mul,one_mul,div_mul_eq_mul_div, mul_div_assoc]
    exact add_le_add (mul_le_mul_of_nonneg_left (flo.trans div) (by norm_num)) u1

/-- Explicit comparison constants for every sufficiently large field. Here C is the
digit-box divisor and D is the denominator of the fixed-order lattice radius. -/
theorem slopeTransversal_degree_bounds (B : Module.Basis ι ℤ R) (red : R → K) (i : Fin k)
    (h : ℕ) (card : Fintype.card ι = h) (hh : 0 < h) (C D : ℝ) (hC : 0 < C) (hD : 0 < D)
    (large : 1 ≤ (Fintype.card K:ℝ)^(1/(h:ℝ))/D) :
    let q : ℝ := Fintype.card K
    let T := q^(1/(h:ℝ))/D
    let e := digitExponent i
    let deg : ℝ := (slopeTransversal E (digitSlopes B T C i) red i).totalDegree
    (D^(e*h))⁻¹/(2*C)^h * q^(1+e) ≤ deg ∧
      deg ≤ (2/C+1)^h*(D^(e*h))⁻¹ * q^(1+e) := by
  let q : ℝ := Fintype.card K
  let T := q^(1/(h:ℝ))/D
  let e := digitExponent i
  have q0 : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
  have T0 : 0 < T := by dsimp [T]; positivity
  have h0 : (h:ℝ) ≠ 0 := by exact_mod_cast hh.ne'
  have poweq : (T^e)^h = (D^(e*h))⁻¹*q^e := by
    rw [← Real.rpow_mul_natCast T0.le, radius_power q D h q0 hD, mul_div_cancel_right₀ e h0]
  have qr : q^(1+e) = q*q^e := by rw [Real.rpow_add q0,Real.rpow_one]
  obtain ⟨lo,hi⟩ := radix_volume B T C large hC i
  rw [card,div_pow,poweq] at lo
  rw [card,mul_pow,poweq] at hi
  change _ ≤ ((slopeTransversal E (digitSlopes B T C i) red i).totalDegree:ℝ) ∧ _ ≤ _
  rw [slopeTransversal_degree,Nat.cast_mul]
  change (D^(e*h))⁻¹/(2*C)^h*q^(1+e) ≤ q*_ ∧ q*_ ≤ (2/C+1)^h*(D^(e*h))⁻¹*q^(1+e)
  rw [qr]
  constructor
  · convert mul_le_mul_of_nonneg_left lo q0.le using 1
    ring
  · convert mul_le_mul_of_nonneg_left hi q0.le using 1
    ring

/-- In the paper's order the constants depend only on the fixed order, the dimension,
and the coordinate. They are uniform over the field and every reduction map. -/
theorem fixed_order_transversal_degree_bounds {h : ℕ} (O : FixedOrderData ι R h) (hh : 0 < h)
    (i : Fin k) :
    ∃ c > (0:ℝ), ∃ C > (0:ℝ), ∃ Q : ℕ, ∀ (K : Type*) [Field K] [Fintype K]
      (E : Type*) [Field E] [Algebra K E] (red : R →+* K), Q ≤ Fintype.card K →
      let q : ℝ := Fintype.card K
      let T := q^(1/(h:ℝ))/(10*h^2*O.basisBound^2)
      let deg : ℝ := (slopeTransversal E (digitSlopes O.basis T (digitScale k h O.basisBound) i) red i).totalDegree
      c*q^(1+digitExponent i) ≤ deg ∧ deg ≤ C*q^(1+digitExponent i) := by
  let D := 10*(h:ℝ)^2*O.basisBound^2
  let A := digitScale k h O.basisBound
  have hp : 0 < O.basisBound := lt_of_lt_of_le zero_lt_one O.one_le_bound
  have hD : 0 < D := by dsimp [D]; positivity
  have hA : 0 < A := by dsimp [A,digitScale]; positivity
  refine ⟨(D^(digitExponent i*h))⁻¹/(2*A)^h,by positivity,
    (2/A+1)^h*(D^(digitExponent i*h))⁻¹,by positivity,
    ⌈(D*1)^h⌉₊,?_⟩
  intro K _ _ E _ _ red bound
  exact slopeTransversal_degree_bounds E O.basis red i h O.card_basis hh A D hA hD
    (radius_large_of_card _ h hh D 1 hD zero_le_one bound)

end
end Nikodym
