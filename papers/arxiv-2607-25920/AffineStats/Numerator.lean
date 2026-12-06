import AffineStats.ForcedBad
import AffineStats.NiceCount

/-! Disjointness of the nice extension families and the numerator in §3. -/

open Module
open scoped BigOperators Classical

namespace AffineStats

local notation "F₂" => ZMod 2

variable {V : Type*} [AddCommGroup V] [Module F₂ V]

/-- One flat cannot belong to two different extension families: its intersection
direction recovers the coannihilator, and dualizing recovers the original plane. -/
theorem extension_plane_unique [FiniteDimensional F₂ V] (W : Submodule F₂ V) {a d : ℕ}
    (L M : Plane (Dual F₂ W) a) (Q : Flat V d)
    (hL : Q.val.direction ⊓ W = L.val.dualCoannihilator.map W.subtype)
    (hM : Q.val.direction ⊓ W = M.val.dualCoannihilator.map W.subtype) : L = M := by
  have hc : L.val.dualCoannihilator = M.val.dualCoannihilator :=
    Submodule.map_injective_of_injective (show Function.Injective W.subtype from Subtype.val_injective)
      (hL.symm.trans hM)
  apply Subtype.ext
  simpa only [Subspace.dualCoannihilator_dualAnnihilator_eq] using congrArg Submodule.dualAnnihilator hc

variable [Finite V] [FiniteDimensional F₂ V]

private instance (W : Submodule F₂ V) : Finite (Dual F₂ W) :=
  Finite.of_injective (fun f : Dual F₂ W ↦ (f : W → F₂)) DFunLike.coe_injective

/-- Summing the bounds from Claim 3.4 over the nice planes creates no duplicate bad flats. -/
theorem bad_count_nice (W : Submodule F₂ V) (A : Set V) (s : ℕ) {a d : ℕ} (ha : 2 ≤ a)
    (hV : finrank F₂ V = d+a) (hW : finrank F₂ W = d+1) :
    Nat.card (NicePlanes (fourierSupport (W.subtype ⁻¹' A)) a) * 2^(a^2-a+1) ≤
      Nat.card {Q : Flat V d // ((Q.val : Set V) ∩ A).ncard ≠ s} := by
  classical
  let N := NicePlanes (fourierSupport (W.subtype ⁻¹' A)) a
  let B (L : N) := {Q : ExtensionFamily W (L.val.val.dualCoannihilator.map W.subtype) d //
    ((Q.val.val : Set V) ∩ A).ncard ≠ s}
  letI : Fintype N := Fintype.ofFinite _
  let project (p : (L : N) × B L) : {Q : Flat V d // ((Q.val : Set V) ∩ A).ncard ≠ s} :=
    ⟨p.2.val.val, p.2.property⟩
  have inj : Function.Injective project := by
    rintro ⟨L,Q⟩ ⟨M,R⟩ eqv
    have hQ : Q.val.val = R.val.val := congrArg Subtype.val eqv
    have hR : Q.val.val.val.direction ⊓ W = M.val.val.dualCoannihilator.map W.subtype :=
      hQ ▸ R.val.property
    have hLM : L = M := Subtype.ext (extension_plane_unique W L.val M.val Q.val.val Q.val.property hR)
    subst M
    exact congrArg (Sigma.mk L) (Subtype.ext (Subtype.ext hQ))
  calc
    _ = ∑ _ : N, 2^(a^2-a+1) := by
      change Nat.card N * _ = _
      rw [Nat.card_eq_fintype_card, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_id]
    _ ≤ ∑ L : N, Nat.card (B L) :=
      Finset.sum_le_sum fun L _ ↦ forced_bad W A L.val L.property ha hV hW s
    _ = Nat.card ((L : N) × B L) := Nat.card_sigma.symm
    _ ≤ _ := Nat.card_le_card_of_injective project inj

/-- The source numerator estimate with the positive denominator cleared. -/
theorem bad_numerator_nat (W : Submodule F₂ V) (A : Set V) (s : ℕ) {a d k : ℕ}
    (hV : finrank F₂ V = d+a) (hW : finrank F₂ W = d+1) (ha : 2 ≤ a) (hkd : k ≤ d)
    (h0 : 0 ∈ fourierSupport (W.subtype ⁻¹' A))
    (low : 2^(d-k) ≤ (fourierSupport (W.subtype ⁻¹' A)).ncard)
    (high : (fourierSupport (W.subtype ⁻¹' A)).ncard ≤ 2^(d+1-k)) :
    ((2^(d-k)-1) * (∏ i ∈ Finset.range (a-1), (2^(d+1) - 2^(d-k+(i+1)+1)))) * 2^(a^2-a+1) ≤
      Nat.card {Q : Flat V d // ((Q.val : Set V) ∩ A).ncard ≠ s} * ∏ i ∈ Finset.range (a-1), (2^a-2^(i+1)) := by
  have hn := nice_count_nat h0 (show 0 < a by omega)
    ((Subspace.dual_finrank_eq (K := F₂) (V := W)).trans hW) low high hkd
  have hb := bad_count_nice W A s ha hV hW
  have hb' := Nat.mul_le_mul_right (∏ i ∈ Finset.range (a-1), (2^a-2^(i+1))) hb
  exact (Nat.mul_le_mul_right _ hn).trans (by simpa only [Nat.mul_right_comm] using hb')

/-- The fraction in the paper's lower bound for the number of bad d-flats. -/
theorem bad_numerator (W : Submodule F₂ V) (A : Set V) (s : ℕ) {a d k : ℕ}
    (hV : finrank F₂ V = d+a) (hW : finrank F₂ W = d+1) (ha : 2 ≤ a) (hkd : k ≤ d)
    (h0 : 0 ∈ fourierSupport (W.subtype ⁻¹' A))
    (low : 2^(d-k) ≤ (fourierSupport (W.subtype ⁻¹' A)).ncard)
    (high : (fourierSupport (W.subtype ⁻¹' A)).ncard ≤ 2^(d+1-k)) :
    (((2^(d-k)-1) * (∏ i ∈ Finset.range (a-1), (2^(d+1) - 2^(d-k+(i+1)+1))) : ℕ) : ℝ) /
      (∏ i ∈ Finset.range (a-1), (2^a-2^(i+1)) : ℕ) * 2^(a^2-a+1) ≤
      Nat.card {Q : Flat V d // ((Q.val : Set V) ∩ A).ncard ≠ s} := by
  have hn := nice_count h0 (show 0 < a by omega)
    ((Subspace.dual_finrank_eq (K := F₂) (V := W)).trans hW) low high hkd
  refine (mul_le_mul_of_nonneg_right hn (by positivity)).trans ?_
  exact_mod_cast bad_count_nice W A s ha hV hW

end AffineStats
