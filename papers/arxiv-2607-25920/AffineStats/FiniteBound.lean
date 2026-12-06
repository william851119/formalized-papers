import AffineStats.NiceCount
import AffineStats.Cosets
import AffineStats.GoodAmbient
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.LinearCombination

/-! Normalization of the numerator and denominator in the proof of Proposition 3.1. -/

namespace AffineStats

open Module Finset
open scoped BigOperators Classical

def niceDenominator (a : ℕ) : ℕ := ∏ i ∈ range (a-1), (2^a-2^(i+1))

def badNumerator (d k a : ℕ) : ℕ :=
  ((2^(d-k)-1) * ∏ i ∈ range (a-1), (2^(d+1) - 2^(d-k+(i+1)+1))) * 2^(a^2-a+1)

private def frameFactors (n a : ℕ) : ℕ := ∏ i ∈ range a, (2^n-2^i)

noncomputable def normalizedFactors (n a : ℕ) : ℝ :=
  ∏ i ∈ range a, (1-(1/2:ℝ)^(n-i))

noncomputable def lowerBadDensity (d k a : ℕ) : ℝ :=
  (1/2:ℝ)^k * (1-(1/2:ℝ)^(d-k)) * (1-(1/2:ℝ)^a) *
    ∏ i ∈ range (a-1), (1-(1/2:ℝ)^(k-(i+1)))

private theorem factors_pos {n a : ℕ} (ha : a ≤ n) : 0 < frameFactors n a := by
  apply Finset.prod_pos
  intro i hi
  exact Nat.sub_pos_of_lt (Nat.pow_lt_pow_right (by decide) ((Finset.mem_range.mp hi).trans_le ha))

private theorem niceDen_pos (a : ℕ) : 0 < niceDenominator a := by
  apply Finset.prod_pos
  intro i hi
  have := Finset.mem_range.mp hi
  exact Nat.sub_pos_of_lt (Nat.pow_lt_pow_right (by decide) (by omega))

private theorem fullFrameFactors {a : ℕ} (ha : 0<a) :
    frameFactors a a = (2^a-1) * niceDenominator a := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  simp [frameFactors, niceDenominator, Finset.prod_range_succ', mul_comm]

private abbrev K := ZMod 2
variable {V : Type*} [AddCommGroup V] [Module K V] [Finite V]

private noncomputable def annihilatorPlanes {d a : ℕ} (hm : finrank K V = d+a) :
    Plane V d ≃ Plane (Dual K V) a where
  toFun U := ⟨U.val.dualAnnihilator, by
    have h := Subspace.finrank_add_finrank_dualAnnihilator_eq U.val
    rw [U.property, hm] at h
    exact Nat.add_left_cancel h⟩
  invFun L := ⟨L.val.dualCoannihilator, by
    have h := Subspace.finrank_add_finrank_dualCoannihilator_eq L.val
    rw [L.property,hm] at h
    omega⟩
  left_inv U := Subtype.ext Subspace.dualAnnihilator_dualCoannihilator_eq
  right_inv L := Subtype.ext Subspace.dualCoannihilator_dualAnnihilator_eq

private instance : Finite (Dual K V) := Finite.of_injective _ (DFunLike.coe_injective (F := V →ₗ[K] K))

private theorem flat_factors {d a : ℕ} (hm : finrank K V = d+a) :
    Nat.card (Flat V d) * frameFactors a a = 2^a * frameFactors (d+a) a := by
  have hd : finrank K (Dual K V) = d+a := Subspace.dual_finrank_eq.trans hm
  rw [card_flats,hm,Nat.add_sub_cancel_left,Nat.card_congr (annihilatorPlanes hm), mul_assoc]
  congr 1
  unfold frameFactors
  rw [← Fin.prod_univ_eq_prod_range, ← Fin.prod_univ_eq_prod_range,
    grassmann_card_mul (V := Dual K V) a (hd.symm ▸ Nat.le_add_left a d),hd]

private theorem factor_scale {n i : ℕ} (hi : i ≤ n) :
    ((2^n-2^i : ℕ) : ℝ) = 2^n*(1-(1/2:ℝ)^(n-i)) := by
  rw [Nat.cast_sub (Nat.pow_le_pow_right (by decide) hi)]
  push_cast
  have eq : (2:ℝ)^n = 2^i*2^(n-i) := by rw [← pow_add,Nat.add_sub_of_le hi]
  rw [eq]
  simp only [div_pow, one_pow]
  field_simp

private theorem frameFactors_scale {n a : ℕ} (ha : a≤n) :
    (frameFactors n a : ℝ) = (2:ℝ)^(n*a)*normalizedFactors n a := by
  unfold frameFactors normalizedFactors
  rw [Nat.cast_prod]
  simp_rw [Finset.prod_congr rfl (fun i hi => factor_scale (n := n) (i := i) ((mem_range.mp hi).le.trans ha))]
  rw [Finset.prod_mul_distrib]
  simp [pow_mul]

/-- The denominator in the paper: count complementary planes through the dual
annihilator, then choose one of the 2^a cosets. -/
theorem all_flats_gaussian {d a : ℕ} (hm : finrank K V = d+a) :
    (Nat.card (Flat V d) : ℝ) = 2^a * gaussian (d+a) a := by
  have hd : finrank K (Dual K V) = d+a := Subspace.dual_finrank_eq.trans hm
  rw [card_flats, hm, Nat.add_sub_cancel_left, Nat.card_congr (annihilatorPlanes hm),
    Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, grassmann_card (V := Dual K V) a (hd.symm ▸ Nat.le_add_left a d), hd]

theorem all_flats_normalized {d a : ℕ} (hm : finrank K V = d+a) :
    (Nat.card (Flat V d) : ℝ) =
      2^(a*(d+1)) * normalizedFactors (d+a) a / normalizedFactors a a := by
  have p : 0 < (frameFactors a a : ℝ) := by exact_mod_cast factors_pos (le_refl a)
  have q : 0 < normalizedFactors a a := by
    rw [frameFactors_scale (le_rfl : a≤a)] at p
    exact pos_of_mul_pos_right p (by positivity)
  have h := flat_factors hm
  have real_h : (Nat.card (Flat V d) : ℝ) * frameFactors a a =
      (2:ℝ)^a * frameFactors (d+a) a := by exact_mod_cast h
  rw [frameFactors_scale (le_rfl : a≤a), frameFactors_scale (Nat.le_add_left a d)] at real_h
  apply (eq_div_iff q.ne').mpr
  have eq : (2:ℝ)^(a*(d+1)) * 2^(a*a) = 2^a * 2^((d+a)*a) := by
    rw [← pow_add, ← pow_add]; congr 1; ring
  apply (mul_right_cancel₀ (show (2:ℝ)^(a*a) ≠ 0 by positivity))
  linear_combination real_h - normalizedFactors (d+a) a * eq

private theorem normalized_self (a : ℕ) :
    normalizedFactors a a = ∏ i ∈ Ioc 0 a, (1-(1/2:ℝ)^i) := by
  induction a with
  | zero => simp [normalizedFactors]
  | succ a ih =>
    rw [Finset.prod_Ioc_succ_top (Nat.zero_le a), ← ih]
    simp [normalizedFactors, Finset.prod_range_succ', Nat.add_sub_add_right]

/-- Both expressions for the number of flats in (all-flats), including the
source's increasing order of indices in the denominator. -/
theorem all_flats_source {d a : ℕ} (hm : finrank K V = d+a) :
    (Nat.card (Flat V d) : ℝ) = 2^a * gaussian (d+a) a ∧
    (Nat.card (Flat V d) : ℝ) = 2^(a*(d+1)) *
      (∏ i ∈ range a, (1-(1/2:ℝ)^((d+a)-i))) / ∏ i ∈ Ioc 0 a, (1-(1/2:ℝ)^i) :=
  ⟨all_flats_gaussian hm, by rw [all_flats_normalized hm, normalized_self, normalizedFactors]⟩

private noncomputable def wing (k a : ℕ) : ℝ :=
  ∏ i ∈ range (a-1), (1-(1/2:ℝ)^(k-(i+1)))

private def numeratorExp (d k a : ℕ) := (d-k)+(d+1)*(a-1)+(a^2-a+1)

private theorem numerator_scale {d k a : ℕ} (hkd : k≤d) (hak : a≤k) :
    (badNumerator d k a : ℝ) = 2^(numeratorExp d k a) * (1-(1/2:ℝ)^(d-k)) * wing k a := by
  have lead := factor_scale (n := d-k) (i := 0) (Nat.zero_le _)
  simp only [pow_zero, Nat.sub_zero] at lead
  have term (i : ℕ) (hi : i ∈ range (a-1)) :
      ((2^(d+1)-2^(d-k+(i+1)+1) : ℕ) : ℝ) =
      2^(d+1)*(1-(1/2:ℝ)^(k-(i+1))) := by
    have := mem_range.mp hi
    rw [factor_scale (by omega : d-k+(i+1)+1≤d+1), show d+1-(d-k+(i+1)+1)=k-(i+1) by omega]
  unfold badNumerator wing numeratorExp
  rw [Nat.cast_mul, Nat.cast_mul, lead, Nat.cast_prod, Finset.prod_congr rfl term,
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
  push_cast
  conv_rhs => lhs; lhs; rw [pow_add, pow_add, pow_mul]
  ring

private theorem numerator_exp_cancel {d k a : ℕ} (hkd : k≤d) (ha : 0<a) :
    numeratorExp d k a + k = (d+a)*a := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  have sq : (t+1)^2 = (t+1) + (t^2+t) := by ring
  simp only [numeratorExp, sq, Nat.add_sub_cancel_left, Nat.add_one_sub_one]
  have := Nat.sub_add_cancel hkd
  nlinarith

private theorem normalized_pos {n a : ℕ} (h : a≤n) : 0 < normalizedFactors n a := by
  have pos : (0:ℝ) < frameFactors n a := by exact_mod_cast factors_pos h
  rw [frameFactors_scale h] at pos
  exact pos_of_mul_pos_right pos (by positivity)

private theorem normalized_le_one (n a : ℕ) : normalizedFactors n a ≤ 1 := by
  apply Finset.prod_le_one
  · intro i _
    exact sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num))
  · intro i _
    exact sub_le_self _ (by positivity)

private theorem lowerBadDensity_bounds (d k a : ℕ) :
    0 ≤ lowerBadDensity d k a ∧ lowerBadDensity d k a ≤ (1/2:ℝ)^k := by
  have cap (e : ℕ) : 0 ≤ 1-(1/2:ℝ)^e ∧ 1-(1/2:ℝ)^e ≤ 1 :=
    ⟨sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num)),sub_le_self _ (by positivity)⟩
  have wing0 : 0 ≤ wing k a := Finset.prod_nonneg (fun i _ => (cap _).1)
  have wing1 : wing k a ≤ 1 := Finset.prod_le_one (fun i _ => (cap _).1) (fun i _ => (cap _).2)
  change 0 ≤ _ * _ * _ * wing k a ∧ _ * _ * _ * wing k a ≤ _
  have c0 := (cap (d-k)).1
  have a0 := (cap a).1
  exact ⟨by positivity, calc
    _ ≤ (1/2:ℝ)^k * 1 * 1 * 1 := by gcongr <;> exact (cap _).2
    _ = _ := by ring⟩

/-- The lower bound for the bad fraction immediately before the denominator
is discarded, with the paper's normalization of each dyadic product. -/
theorem bad_fraction_normalization {d k a : ℕ} (hm : finrank K V = d+a)
    (hkd : k≤d) (hak : a≤k) (ha : 0<a) :
    (badNumerator d k a : ℝ) / (niceDenominator a * (Nat.card (Flat V d) : ℝ)) =
      lowerBadDensity d k a / normalizedFactors (d+a) a := by
  have posD : 0 < (niceDenominator a : ℝ) := by exact_mod_cast niceDen_pos a
  have posF : 0 < (frameFactors (d+a) a : ℝ) := by exact_mod_cast factors_pos (Nat.le_add_left a d)
  have bb : 0 < (2:ℝ)^a-1 := sub_pos.mpr (one_lt_pow₀ (by norm_num) ha.ne')
  have hcounts := flat_factors hm
  rw [fullFrameFactors ha] at hcounts
  have powpos : (1:ℕ) ≤ 2^a := Nat.one_le_pow _ _ (by decide)
  have hreal : (Nat.card (Flat V d) : ℝ) * ((2^a-1) * niceDenominator a) =
      2^a * (frameFactors (d+a) a : ℝ) := by exact_mod_cast hcounts
  have posN : 0 < (Nat.card (Flat V d) : ℝ) := by
    by_contra! h
    nlinarith [mul_nonpos_of_nonpos_of_nonneg h (mul_nonneg bb.le posD.le),
      mul_pos (by positivity : (0:ℝ)<2^a) posF]
  have eq : (badNumerator d k a : ℝ) / (niceDenominator a * (Nat.card (Flat V d) : ℝ)) =
      (badNumerator d k a * (2^a-1) : ℝ) / (2^a * (frameFactors (d+a) a : ℝ)) := by
    apply (div_eq_div_iff (mul_ne_zero posD.ne' posN.ne') (mul_ne_zero (by positivity) posF.ne')).mpr
    linear_combination -(badNumerator d k a : ℝ) * hreal
  rw [eq, numerator_scale hkd hak, frameFactors_scale (Nat.le_add_left a d)]
  have factor : (2:ℝ)^a-1 = 2^a*(1-(1/2:ℝ)^a) := by
    have t := factor_scale (n := a) (i := 0) (Nat.zero_le _)
    simp only [pow_zero,Nat.sub_zero, Nat.cast_sub powpos, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] at t
    exact t
  have cancel : (2:ℝ)^((d+a)*a) = 2^(numeratorExp d k a)*2^k := by
    rw [← pow_add, numerator_exp_cancel hkd ha]
  rw [factor,cancel]
  change _ = ((1/2:ℝ)^k * _ * _ * wing k a) / _
  simp only [div_pow, one_pow]
  field_simp

/-- The complementary bad-event count gives 1 minus the paper statistic. -/
theorem one_sub_flatDensity {s d : ℕ} (A : Set V) (h : Nonempty (Flat V d)) :
    1 - flatDensity d s A =
      (Nat.card {Q : Flat V d // ((Q.val : Set V) ∩ A).ncard ≠ s} : ℝ) / Nat.card (Flat V d) := by
  let G := {Q : Flat V d | ((Q.val : Set V) ∩ A).ncard = s}
  have split := Set.ncard_add_ncard_compl G
  have cast : (G.ncard : ℝ) + Gᶜ.ncard = Nat.card (Flat V d) := by exact_mod_cast split
  have pos : (0:ℝ) < Nat.card (Flat V d) := by exact_mod_cast Nat.card_pos
  change 1 - (G.ncard : ℝ) / _ = (Gᶜ.ncard : ℝ) / _
  field_simp
  linarith

/-- The normalized lower bound for the actual proportion of bad flats in the
small-density branch, before dropping the final product denominator. -/
theorem bad_fraction_of_count {d k a s : ℕ} (A : Set (Space (d+a)))
    (ha : 0<a) (hak : a≤k) (hkd : k≤d)
    (count : badNumerator d k a ≤ Nat.card {Q : Flat (Space (d+a)) d //
      ((Q.val : Set _) ∩ A).ncard ≠ s} * niceDenominator a) :
    lowerBadDensity d k a / normalizedFactors (d+a) a ≤ 1-flatDensity d s A := by
  let N := Nat.card (Flat (Space (d+a)) d)
  let B := Nat.card {Q : Flat (Space (d+a)) d // ((Q.val : Set _) ∩ A).ncard ≠ s}
  have hm : finrank K (Space (d+a)) = d+a := Module.finrank_fin_fun (R := K)
  have nonempty : Nonempty (Flat (Space (d+a)) d) := nonempty_flat (Nat.le_add_right d a)
  have posN : (0:ℝ)<N := by exact_mod_cast Nat.card_pos
  have posD : (0:ℝ)<niceDenominator a := by exact_mod_cast niceDen_pos a
  have cnt : (badNumerator d k a : ℝ) ≤ B*niceDenominator a := by exact_mod_cast count
  have ratio : (badNumerator d k a : ℝ) / (niceDenominator a*N) ≤ B/N := by
    apply (div_le_div_iff₀ (mul_pos posD posN) posN).mpr
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right cnt posN.le
  rw [show N = Nat.card (Flat (Space (d+a)) d) from rfl, bad_fraction_normalization hm hkd hak ha] at ratio
  rw [one_sub_flatDensity A nonempty]
  exact ratio

/-- Normalize the geometric count on sets of small bad density and take
the maximum over A. Sets of larger bad density satisfy the bound directly. -/
theorem finite_upper_of_count {d k a s : ℕ} (ha : 0<a) (hak : a≤k) (hkd : k≤d)
    (count : ∀ A : Set (Space (d+a)), 1-flatDensity d s A < (1/2:ℝ)^k →
      badNumerator d k a ≤
        Nat.card {Q : Flat (Space (d+a)) d // ((Q.val : Set _) ∩ A).ncard ≠ s} * niceDenominator a) :
    lambdaFinite (d+a) d s ≤ 1-lowerBadDensity d k a := by
  obtain ⟨A,hA⟩ := lambdaFinite_attained (d+a) d s
  rw [← hA]
  have bound := lowerBadDensity_bounds d k a
  by_cases rare : 1-flatDensity d s A < (1/2:ℝ)^k
  · have ratio := bad_fraction_of_count A ha hak hkd (count A rare)
    have denom := normalized_pos (Nat.le_add_left a d)
    have small := normalized_le_one (d+a) a
    have corrected : lowerBadDensity d k a ≤ lowerBadDensity d k a / normalizedFactors (d+a) a :=
      (le_div_iff₀ denom).mpr (mul_le_of_le_one_right bound.1 small)
    have h := corrected.trans ratio
    linarith
  · linarith only [bound.2, rare]

/-- Proposition 3.1. For every positive odd j satisfying the paper's support
range, the affine statistic is bounded by the normalized bad-density product.
The geometric argument also proves this bound when j exceeds that range. -/
theorem proposition_three_one {d k a j : ℕ} (ha : 2≤a) (hak : a≤k) (hkd : k≤d) (odd : Odd j) :
    lambdaFinite (d+a) d (j*2^k) ≤ 1-lowerBadDensity d k a :=
  finite_upper_of_count (by omega) hak hkd (fun A rare => bad_numerator_of_rare A ha hak hkd odd rare)

end AffineStats
