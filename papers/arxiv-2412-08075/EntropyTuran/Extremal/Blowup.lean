import EntropyTuran.Extremal.Sampling
import EntropyTuran.SpectralFamily

namespace EntropyTuran.Extremal
open Finset Filter CliquePowers Spectral
open scoped Classical Topology
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {B : Finset (Finset V)} {k : ℕ}

/-- The mean number of edges in an n-vertex random blowup of a weighted template. -/
theorem expected_pullback (hu : Uniform B k) (w : V → ℝ) (ht : ∑ v,w v=1) (n : ℕ) :
    (∑ x : Fin n → V,(∏ i,w (x i))*((pullback B k x).card:ℝ)) = n.choose k*polynomial B k w := by
  simp only [pullback,natCast_card_filter,mul_sum]
  rw [sum_comm]
  have one (E : Finset (Fin n)) (he : E∈(univ : Finset (Fin n)).powersetCard k) :=
    sample_edge hu w ht (mem_powersetCard.mp he).2
  rw [sum_congr rfl one]
  simp

theorem polynomial_le_extremal {F : Family} (hu : Uniform B k) (free : HomFree F B)
    (w : V → ℝ) (hw : w ∈ stdSimplex ℝ V) {n : ℕ} (size : k≤n) :
    polynomial B k w ≤ extremalDensity F k n := by
  have bound (x : Fin n → V) := card_le_extremal (pullback_uniform B k x) (free.of_hom (pullback_hom B k x)).free
  have le : (∑ x : Fin n → V,(∏ i,w (x i))*((pullback B k x).card:ℝ)) ≤
      ∑ x : Fin n → V,(∏ i,w (x i))*(extremalNumber F k n:ℝ) := by
    apply sum_le_sum
    intro x _
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast bound x) (prod_nonneg (fun _ _=>hw.1 _))
  rw [expected_pullback hu w hw.2,←sum_mul, product_total w hw.2,one_mul] at le
  exact (le_div_iff₀ (Nat.cast_pos.mpr (Nat.choose_pos size))).mpr (by rwa [mul_comm])

/-- Every hom-free radius is already bounded above by each finite extremal density. -/
theorem radius_le_extremal {F : Family} (hu : Uniform B k) (free : HomFree F B) {n : ℕ} (size : k≤n) :
    radius B k 1 ≤ extremalDensity F k n := by
  rw [radius_one B hu]
  refine csSup_le ?_ ?_
  · exact ⟨0,Or.inl rfl⟩
  rintro y (rfl|⟨w,hw,rfl⟩)
  · exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  · rw [←unordered_polynomial B hu]
    exact polynomial_le_extremal hu free w hw size

def allowed (F : Family) (k n : ℕ) (A : Finset (Finset (Fin n))) : Prop := Uniform A k ∧ HomFree F A

def blowupSup (F : Family) (k : ℕ) : ℝ := sSup (radiusValues k (allowed F k))

theorem extremalDensity_le_one (F : Family) (k n : ℕ) : extremalDensity F k n ≤ 1 := by
  by_cases size : k≤n
  · exact (div_le_one (Nat.cast_pos.mpr (Nat.choose_pos size))).mpr (by exact_mod_cast extremalNumber_le F k n)
  · simp [extremalDensity,Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge size)]

theorem blowupSup_le_extremal (F : Family) {k n : ℕ} (size : k≤n) : blowupSup F k ≤ extremalDensity F k n := by
  refine csSup_le ?_ ?_
  · exact ⟨0,Or.inl rfl⟩
  rintro y (rfl|⟨m,A,⟨uniform,free⟩,rfl⟩)
  · exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  · exact radius_le_extremal uniform free size

theorem radiusValues_bdd (F : Family) (k : ℕ) : BddAbove (radiusValues k (allowed F k)) := by
  refine ⟨1,?_⟩
  rintro y (rfl|⟨n,A,⟨uniform,free⟩,rfl⟩)
  · exact zero_le_one
  · exact (radius_le_extremal uniform free (n:=k) le_rfl).trans (extremalDensity_le_one F k k)

theorem blowupSup_nonneg (F : Family) (k : ℕ) : 0≤blowupSup F k :=
  le_csSup (radiusValues_bdd F k) (Or.inl rfl)

theorem radius_le_blowupSup {F : Family} {A : Finset (Finset (Fin n))} (hu : Uniform A k) (hf : HomFree F A) :
    radius A k 1≤blowupSup F k := le_csSup (radiusValues_bdd F k) (Or.inr ⟨n,A,⟨hu,hf⟩,rfl⟩)

end
end EntropyTuran.Extremal
