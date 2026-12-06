import Kakeya.GlobalRank
import Kakeya.PointRank

/-! The sharp density lower bound for Kakeya and almost-Kakeya sets. -/

namespace Kakeya
noncomputable section
variable {F : Type*} [Field F] [Fintype F] {n : ℕ}

theorem almost_index_count (K : Set (Fin (n+1) → F)) (hK : IsAlmostKakeya K)
    (k : ℕ) (hk : 0<k) :
    (testIndices n (Fintype.card F) (Fintype.card F*k)).card ≤
      K.ncard*(((2*Fintype.card F-1)*k+n).choose (n+1)) +
      (Fintype.card F)^(n+1)*(highIndices n (Fintype.card F) (Fintype.card F*k) ((2*Fintype.card F-1)*k)).card := by
  let q := Fintype.card F
  have qp : 0<q := Fintype.card_pos
  apply global_index_count K hK k hk (pointData q (q*k) ((2*q-1)*k))
  intro p B f zero b hb a t eq
  exact pointData_vanishes (Nat.mul_pos qp hk) (Nat.mul_le_mul_right k (by omega)) f zero b hb a t eq

theorem almost_kakeya_cardinality (K : Set (Fin (n+1) → F)) (hK : IsAlmostKakeya K) :
    Fintype.card F^(2*n+1) ≤ K.ncard*(2*Fintype.card F-1)^n :=
  global_count_to_bound K (almost_index_count K hK)

/-- Theorem 1′, for a set containing a line in every normalized direction. -/
theorem almost_kakeya_bound (K : Set (Fin (n+1) → F)) (hK : IsAlmostKakeya K) :
    (Fintype.card F : ℝ)^(n+1)/(2-1/(Fintype.card F : ℝ))^n ≤ K.ncard :=
  cardinal_to_real_bound _ _ _ (Fintype.one_lt_card_iff_nontrivial.mpr inferInstance)
    (almost_kakeya_cardinality K hK)

/-- Theorem 1, for a set containing a line in every nonzero direction. -/
theorem kakeya_bound (K : Set (Fin (n+1) → F)) (hK : IsKakeya K) :
    (Fintype.card F : ℝ)^(n+1)/(2-1/(Fintype.card F : ℝ))^n ≤ K.ncard :=
  almost_kakeya_bound K hK.isAlmostKakeya

/-- The dimension-only density bound stated in the abstract. -/
theorem kakeya_density (K : Set (Fin (n+1) → F)) (hK : IsKakeya K) :
    1/(2:ℝ)^n ≤ (K.ncard:ℝ)/(Fintype.card F:ℝ)^(n+1) := by
  let q : ℝ := Fintype.card F
  have qp : 0 < q := by dsimp [q]; positivity
  have q1 : 1 < q := by dsimp [q]; exact_mod_cast Fintype.one_lt_card_iff_nontrivial.mpr (inferInstance : Nontrivial F)
  have hp : 0 < 2-1/q := by
    have h := (div_lt_iff₀ qp).mpr (by linarith : 1 < 2*q)
    linarith
  have le : (2-1/q)^n ≤ (2:ℝ)^n := by
    apply pow_le_pow_left₀ hp.le
    linarith [one_div_pos.mpr qp]
  change 1/(2:ℝ)^n ≤ _ /q^(n+1)
  rw [div_le_div_iff₀ (by positivity) (pow_pos qp _),one_mul]
  exact ((div_le_iff₀ (pow_pos hp n)).mp (kakeya_bound K hK)).trans
    (mul_le_mul_of_nonneg_left le (Nat.cast_nonneg _))

end
end Kakeya
