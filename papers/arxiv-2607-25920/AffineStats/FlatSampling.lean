import AffineStats.LabeledFlats

/-! The uniform direction and coset sampling statements in §§2 and 4. -/

open Module Finset
open scoped Classical BigOperators
namespace AffineStats

private theorem sigma_mean {I : Type*} [Fintype I] {J : I → Type*} [∀ i, Fintype (J i)]
    {Y : Type*} [Fintype Y] (e : ((i : I) × J i) ≃ Y) (c : ℕ) (hc : ∀ i, Nat.card (J i) = c)
    (f : Y → ℝ) : (𝔼 y, f y) = 𝔼 i, 𝔼 j : J i, f (e ⟨i,j⟩) := by
  have hj (i : I) : Fintype.card (J i) = c := Nat.card_eq_fintype_card.symm.trans (hc i)
  have hy : Fintype.card Y = Fintype.card I * c := by
    rw [← Fintype.card_congr e, Fintype.card_sigma]
    simp [hj]
  simp_rw [Fintype.expect_eq_sum_div_card, hj]
  rw [← e.sum_comp f, Fintype.sum_sigma, hy, Nat.cast_mul, div_eq_mul_inv, mul_inv]
  simp only [div_eq_mul_inv, ← Finset.sum_mul]
  ring

noncomputable local instance {n d : ℕ} : Fintype (Flat (Space n) d) := Fintype.ofFinite _
noncomputable local instance {n d : ℕ} : Fintype (Plane (Space n) d) := Fintype.ofFinite _
noncomputable local instance {n d : ℕ} (U : Plane (Space n) d) :
    Fintype (Space n ⧸ U.val) := Fintype.ofFinite _

/-- The expectation of any statistic on geometric flats equals that obtained
by choosing first a uniform d-plane and then a uniform coset of that plane. -/
theorem uniform_coset_sampling {n d : ℕ} (f : Flat (Space n) d → ℝ) :
    (∑ F, f F) / Nat.card (Flat (Space n) d) =
      (∑ U : Plane (Space n) d, (∑ q : Space n ⧸ U.val, f (cosetFlat U q)) /
        Nat.card (Space n ⧸ U.val)) / Nat.card (Plane (Space n) d) := by
  classical
  have eq := sigma_mean (flatCosetEquiv (V := Space n) d) _ card_cosets f
  simpa only [Fintype.expect_eq_sum_div_card, Nat.card_eq_fintype_card, flatCosetEquiv,
    Equiv.ofBijective_apply] using eq

/-- The plane spanned by the directions of an independent sample. -/
def framePlane {n d : ℕ} (v : Frame (Space n) d) : Plane (Space n) d :=
  ⟨Submodule.span (ZMod 2) (Set.range v.val), by simpa using finrank_span_eq_card v.property⟩

/-- The span of a uniform full-rank frame is uniform on the Grassmannian. -/
theorem uniform_frame_span {n d : ℕ} (f : Plane (Space n) d → ℝ) :
    (∑ v : Frame (Space n) d, f (framePlane v)) / Nat.card (Frame (Space n) d) =
      (∑ U, f U) / Nat.card (Plane (Space n) d) := by
  classical
  let e := Equiv.ofBijective _ (forgetPlane_bijective (V := Space n) d)
  have cardU (U : Plane (Space n) d) :
      Nat.card (Frame U.val d) = ∏ i : Fin d, (2^d-2^i.val : ℕ) := by
    simpa [Frame, U.property, ZMod.card] using
      (card_linearIndependent (K := ZMod 2) (V := U.val) (k := d) U.property.ge)
  have eq := sigma_mean e _ cardU (fun v => f (framePlane v))
  have he (U : Plane (Space n) d) (v : Frame U.val d) : framePlane (e ⟨U,v⟩) = U :=
    Subtype.ext (span_forgetPlane _)
  have hi (U : Plane (Space n) d) : Nonempty (Frame U.val d) := by
    apply (Nat.card_pos_iff.mp ?_).1
    rw [cardU]
    exact Finset.prod_pos (fun i _ => Nat.sub_pos_of_lt (Nat.pow_lt_pow_right (by decide) i.isLt))
  letI : ∀ U : Plane (Space n) d, Nonempty (Frame U.val d) := hi
  simp_rw [he, Fintype.expect_const] at eq
  simpa only [Fintype.expect_eq_sum_div_card, Nat.card_eq_fintype_card] using eq

/-- Both inequalities in the source display for the dependent-direction probability. -/
theorem degeneracy_sum_and_strict_bound {n d : ℕ} (h : d ≤ n) :
    1 - frameFraction n d ≤ (∑ i : Fin d, (2:ℝ)^i.val/2^n) ∧
      (∑ i : Fin d, (2:ℝ)^i.val/2^n) < (2:ℝ)^d/2^n := by
  have geom : (∑ i : Fin d, (2:ℝ)^i.val) = 2^d-1 := by
    rw [Fin.sum_univ_eq_sum_range]
    simpa only [show (2:ℝ)-1=1 by norm_num, mul_one] using geom_sum_mul (2:ℝ) d
  have eq : (∑ i : Fin d, (2:ℝ)^i.val/2^n) = ((2:ℝ)^d-1)/2^n := by
    simp only [div_eq_mul_inv, ← Finset.sum_mul, geom]
  rw [eq]
  exact ⟨degenerate_cube_bound h, div_lt_div_of_pos_right (by linarith) (by positivity)⟩

/-- Display (9), in the dimensions for which the conditioning event has positive probability. -/
theorem flatDensity_le_labeled_div {n d : ℕ} (h : d ≤ n) (A : Set (Space n)) :
    flatDensity d 1 A ≤ singletonCubeProb d A / frameFraction n d := by
  have pos : 0 < frameFraction n d := by
    rw [frameFraction_product h]
    apply Finset.prod_pos
    intro i _
    apply sub_pos.mpr ((div_lt_one (by positivity)).mpr ?_)
    exact pow_lt_pow_right₀ (by norm_num) (i.isLt.trans_le h)
  exact (le_div_iff₀ pos).mpr (by simpa only [mul_comm] using frame_flat_comparison (d := d) A)

end AffineStats
