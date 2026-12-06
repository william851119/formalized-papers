import AffineStats.Hyperplanes
import AffineStats.Numerator

/-! The common translation of A and the selected flat W in §3. -/

open Module
open scoped BigOperators Classical

namespace AffineStats

local notation "F₂" => ZMod 2

/-- Translating the chart origin to zero turns the selected flat into its
direction. The global bad count and the local density are both retained. -/
theorem translate_restriction {n m : ℕ} (H : Flat (Space n) m) (A : Set (Space n)) (d s : ℕ) :
    ∃ B : Set (Space n),
      Nat.card {F : Flat (Space n) d // ((F.val : Set (Space n)) ∩ B).ncard ≠ s} =
        Nat.card {F : Flat (Space n) d // ((F.val : Set (Space n)) ∩ A).ncard ≠ s} ∧
      flatDensity d s (H.val.direction.subtype ⁻¹' B) = flatDensity d s (chartMap H ⁻¹' A) := by
  letI : Nonempty H.val := H.property.1.to_subtype
  let e := flatChart H
  let shift : Space n ≃ᵃ[F₂] Space n := AffineEquiv.vaddConst F₂ (chartMap H 0)
  let B := shift ⁻¹' A
  refine ⟨B, bad_count_affine_equiv shift d s A, ?_⟩
  have hpre : e.linear.toAffineEquiv ⁻¹' (H.val.direction.subtype ⁻¹' B) = chartMap H ⁻¹' A := by
    ext x
    have h := congrArg Subtype.val (e.map_vadd (0 : Space m) x)
    have fp : chartMap H x = (e.linear x : Space n) + chartMap H 0 := by
      simpa only [vadd_eq_add, add_zero] using h
    change (e.linear x : Space n) + chartMap H 0 ∈ A ↔ chartMap H x ∈ A
    rw [← fp]
  rw [← flatDensity_affine_equiv e.linear.toAffineEquiv d s (H.val.direction.subtype ⁻¹' B), hpre]

/-- The selected restriction can be taken linear after translating A, with the
support bounds and balanced intersection from Proposition 3.1. -/
theorem exists_good_linear_restriction {d a k j : ℕ} (A : Set (Space (d+a))) (ha : 2 ≤ a)
    (hak : a ≤ k) (hkd : k ≤ d) (odd : Odd j)
    (rare : 1 - flatDensity d (j*2^k) A < (1/2 : ℝ)^k) :
    ∃ (B : Set (Space (d+a))) (W : Submodule F₂ (Space (d+a))), finrank F₂ W = d+1 ∧
      Nat.card {F : Flat (Space (d+a)) d // ((F.val : Set (Space (d+a))) ∩ B).ncard ≠ j*2^k} =
        Nat.card {F : Flat (Space (d+a)) d // ((F.val : Set (Space (d+a))) ∩ A).ncard ≠ j*2^k} ∧
      (W.subtype ⁻¹' B).ncard = j*2^(k+1) ∧
      (0 : Dual F₂ W) ∈ fourierSupport (W.subtype ⁻¹' B) ∧
      2^(d-k) ≤ (fourierSupport (W.subtype ⁻¹' B)).ncard ∧
      (fourierSupport (W.subtype ⁻¹' B)).ncard ≤ 2^(d+1-k) := by
  obtain ⟨H, hH⟩ := exists_good_restriction (m := d+1) (Nat.le_succ d) (by omega) A (j*2^k)
  obtain ⟨B,hB,hlocal⟩ := translate_restriction H A d (j*2^k)
  refine ⟨B, H.val.direction, H.property.2, hB, ?_⟩
  apply restricted_support_bounds H.property.2 _ odd hkd (by omega)
  rw [hlocal]
  exact hH.trans_lt rare

/-- The source numerator bound for every A in the only branch needing the
nice-plane argument, with the count returned in the original ambient coordinates. -/
theorem bad_numerator_of_rare {d a k j : ℕ} (A : Set (Space (d+a))) (ha : 2 ≤ a)
    (hak : a ≤ k) (hkd : k ≤ d) (odd : Odd j)
    (rare : 1 - flatDensity d (j*2^k) A < (1/2 : ℝ)^k) :
    ((2^(d-k)-1) * (∏ i ∈ Finset.range (a-1), (2^(d+1) - 2^(d-k+(i+1)+1)))) * 2^(a^2-a+1) ≤
      Nat.card {Q : Flat (Space (d+a)) d // ((Q.val : Set (Space (d+a))) ∩ A).ncard ≠ j*2^k} *
        ∏ i ∈ Finset.range (a-1), (2^a-2^(i+1)) := by
  obtain ⟨B,W,hW,hcount,_,h0,hlo,hhi⟩ :=
    exists_good_linear_restriction A ha hak hkd odd rare
  rw [← hcount]
  exact bad_numerator_nat W B (j*2^k) (by simp [Space]) hW ha hkd h0 hlo hhi

end AffineStats
