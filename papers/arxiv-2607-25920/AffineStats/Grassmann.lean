import AffineStats.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Counting subspaces by counting their ordered bases (§2). -/

open Module

namespace AffineStats

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Finite V]

abbrev Frame (V : Type*) [AddCommGroup V] [Module (ZMod 2) V] (d : ℕ) :=
  {v : Fin d → V // LinearIndependent (ZMod 2) v}

def forgetPlane {d : ℕ} (p : (U : Plane V d) × Frame U.1 d) : Frame V d :=
  ⟨p.1.1.subtype ∘ p.2.1, p.2.2.map' _ (LinearMap.ker_eq_bot.mpr Subtype.val_injective)⟩

theorem span_forgetPlane {d : ℕ} (p : (U : Plane V d) × Frame U.1 d) :
    Submodule.span (ZMod 2) (Set.range (forgetPlane p).val) = p.1.val := by
  apply Submodule.eq_of_le_of_finrank_le
  · exact Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact (p.2.val i).property)
  · rw [finrank_span_eq_card (forgetPlane p).property, Fintype.card_fin, p.1.property]

theorem forgetPlane_bijective (d : ℕ) : Function.Bijective (forgetPlane (V := V) (d := d)) := by
  constructor
  · rintro ⟨U,u⟩ ⟨W,w⟩ h
    have same : U = W := Subtype.ext <| (span_forgetPlane ⟨U,u⟩).symm.trans
      ((congrArg (fun x : Frame V d => Submodule.span (ZMod 2) (Set.range x.val)) h).trans
        (span_forgetPlane ⟨W,w⟩))
    subst W
    have hw : u = w := Subtype.ext <| funext fun i => Subtype.ext (congrArg (fun t : Frame V d => t.val i) h)
    cases hw
    rfl
  · rintro ⟨v,hv⟩
    let U := Submodule.span (ZMod 2) (Set.range v)
    have hU : finrank (ZMod 2) U = d := by simpa using finrank_span_eq_card hv
    let u : Fin d → U := fun i => ⟨v i, Submodule.subset_span ⟨i,rfl⟩⟩
    have hu : LinearIndependent (ZMod 2) u := LinearIndependent.of_comp U.subtype hv
    exact ⟨⟨⟨U,hU⟩,⟨u,hu⟩⟩, rfl⟩

/-- Every d-plane has the same number of ordered bases; every independent frame belongs
to exactly one d-plane. This product identity also covers d=0. -/
theorem grassmann_card_mul (d : ℕ) (hd : d ≤ finrank (ZMod 2) V) :
    Nat.card (Plane V d) * (∏ i : Fin d, (2 ^ d - 2 ^ i.val : ℕ)) =
      ∏ i : Fin d, (2 ^ finrank (ZMod 2) V - 2 ^ i.val : ℕ) := by
  classical
  letI := Fintype.ofFinite (Plane V d)
  have frame_card (U : Plane V d) : Nat.card (Frame U.1 d) = ∏ i : Fin d, (2 ^ d - 2 ^ i.val : ℕ) := by
    simpa [Frame, U.property, ZMod.card] using
      (card_linearIndependent (K := ZMod 2) (V := U.1) (k := d) U.property.ge)
  have h := Nat.card_congr (Equiv.ofBijective _ (forgetPlane_bijective (V := V) d))
  rw [Nat.card_sigma, card_linearIndependent (K := ZMod 2) hd] at h
  simpa [frame_card, ZMod.card, Nat.card_eq_fintype_card] using h

/-- The Gaussian binomial coefficient as displayed in §2 (in its range d ≤ n). -/
noncomputable def gaussian (n d : ℕ) : ℝ :=
  ∏ i : Fin d, ((2 : ℝ) ^ (n - i.val) - 1) / ((2 : ℝ) ^ (d - i.val) - 1)

private theorem cast_frame_factor {n i : ℕ} (hi : i ≤ n) :
    ((2 ^ n - 2 ^ i : ℕ) : ℝ) = (2 : ℝ) ^ i * (2 ^ (n-i) - 1) := by
  rw [Nat.cast_sub (Nat.pow_le_pow_right (by decide : 0 < 2) hi)]
  push_cast
  conv_lhs => lhs; rw [← Nat.add_sub_of_le hi, pow_add]
  ring

theorem grassmann_card (d : ℕ) (hd : d ≤ finrank (ZMod 2) V) :
    (Nat.card (Plane V d) : ℝ) = gaussian (finrank (ZMod 2) V) d := by
  let n := finrank (ZMod 2) V
  let f (m i : ℕ) := (2 ^ m - 2 ^ i : ℕ)
  have h := grassmann_card_mul (V := V) d hd
  have cast : (Nat.card (Plane V d) : ℝ) * (∏ i : Fin d, (f d i : ℝ)) =
      ∏ i : Fin d, (f n i : ℝ) := by exact_mod_cast h
  have pos (i : Fin d) : 0 < f d i := Nat.sub_pos_of_lt (Nat.pow_lt_pow_right (by decide) i.isLt)
  have nonzero : (∏ i : Fin d, (f d i : ℝ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => by exact_mod_cast (pos i).ne'
  rw [← eq_div_iff nonzero, ← Finset.prod_div_distrib] at cast
  refine cast.trans (Finset.prod_congr rfl (fun i _ => ?_))
  simp only [f, cast_frame_factor (i.isLt.le.trans hd), cast_frame_factor i.isLt.le, n]
  exact mul_div_mul_left _ _ (by positivity : (2 : ℝ)^i.val ≠ 0)

end AffineStats
