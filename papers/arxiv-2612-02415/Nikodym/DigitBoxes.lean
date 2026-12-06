import Nikodym.DigitMatching
import Nikodym.Dyadic

/-! Specialization of the reduced incidence argument to the source's integral coefficient boxes. -/

open scoped BigOperators
namespace Nikodym

variable {R K ι : Type*} [CommRing R] [Field K] [Fintype ι] {h k : ℕ}

def digitDomain (B : Module.Basis ι ℤ R) (rad : Fin k → ℕ) (h : ℕ) (P : ℝ) : Set (Fin k → R) :=
  Set.pi Set.univ (fun i ↦ coeffBox B ((rad i:ℝ)/(4*((k:ℝ)+1)*h^2*P)))

private theorem ncard_univPi {I α : Type*} [Fintype I] (S : I → Set α) :
    (Set.pi Set.univ S).ncard = ∏ i, (S i).ncard := by
  change Nat.card _ = _
  rw [Nat.card_congr (Equiv.Set.univPi S), Nat.card_pi]
  rfl

omit [Fintype ι] in
theorem digitDomain_ncard (B : Module.Basis ι ℤ R) (rad : Fin k → ℕ) (h : ℕ) (P : ℝ) :
    (digitDomain B rad h P).ncard = ∏ i, (coeffBox B ((rad i:ℝ)/(4*((k:ℝ)+1)*h^2*P))).ncard :=
  ncard_univPi _

theorem digitDomain_finite (B : Module.Basis ι ℤ R) (rad : Fin k → ℕ) (h : ℕ) (P : ℝ) :
    (digitDomain B rad h P).Finite := Set.Finite.pi (fun _ ↦ coeffBox_finite _ _)

omit [Fintype ι] in
theorem digitImage_ncard (B : Module.Basis ι ℤ R) (rad : Fin k → ℕ) (rr : ∀ i, 2 ≤ rad i)
    (hh : 0 < h) (P : ℝ) (hP : 1 ≤ P) :
    (digitMap rad '' digitDomain B rad h P).ncard =
      ∏ i, (coeffBox B ((rad i:ℝ)/(4*((k:ℝ)+1)*h^2*P))).ncard := by
  have oneH : (1:ℝ) ≤ h := by exact_mod_cast hh
  have den : 4 ≤ 4*((k:ℝ)+1)*h^2*P := by
    calc
      4 ≤ 4*((k:ℝ)+1) := by linarith [Nat.cast_nonneg (α:=ℝ) k]
      _ ≤ 4*((k:ℝ)+1)*h^2 := le_mul_of_one_le_right (by positivity) (one_le_pow₀ oneH)
      _ ≤ _ := le_mul_of_one_le_right (by positivity) hP
  rw [← digitDomain_ncard]
  apply Set.InjOn.ncard_image
  apply (mixed_digit_injective B rad (fun i ↦ (by omega : 0 < 2).trans_le (rr i))).mono
  intro w hw i t
  have a := hw i (Set.mem_univ _) t
  have r2 : (2:ℝ) ≤ rad i := by exact_mod_cast rr i
  apply a.trans
  calc
    _ ≤ (rad i:ℝ)/4 := div_le_div_of_nonneg_left (by positivity) (by norm_num) den
    _ ≤ _ := by linarith

omit [Fintype ι] in
/-- The actual coefficient box containing the entire digit image. -/
theorem digitImage_in_box (B : Module.Basis ι ℤ R) (rad : Fin k → ℕ) (hr : ∀ i, 0 < rad i)
    (hh : 0 < h) (P T : ℝ) (hP : 0 < P) (T0 : 0 ≤ T)
    (cap : ∀ i, (rad i:ℝ) * (rad i * digitWeight rad i : ℕ) ≤ T) :
    digitMap rad '' digitDomain B rad h P ⊆ coeffBox B (T/(4*h^2*P)) := by
  have hreal : (0:ℝ) < h := by exact_mod_cast hh
  have den : 0 < 4*((k:ℝ)+1)*h^2*P := by positivity
  rintro x ⟨w,hw,rfl⟩ t
  change |(B.repr (digitMap rad w) t : ℝ)| ≤ _
  have W (i : Fin k) : |(B.repr (w i) t : ℝ)| ≤ (rad i:ℝ)/(4*((k:ℝ)+1)*h^2*P) :=
    hw i (Set.mem_univ _) t
  rw [repr_digitMap]
  simp only [digitMap, nsmul_eq_mul, Int.cast_sum, Int.cast_mul, Int.cast_natCast]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _i : Fin k, T/(4*((k:ℝ)+1)*h^2*P) := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul, Nat.abs_cast]
      apply (mul_le_mul_of_nonneg_left (W i) (Nat.cast_nonneg _)).trans
      rw [← mul_div_assoc, mul_comm]
      apply div_le_div_of_nonneg_right _ den.le
      have one : (1:ℝ) ≤ rad i := by exact_mod_cast (hr i)
      have le := le_mul_of_one_le_left (Nat.cast_nonneg (rad i * digitWeight rad i) (α := ℝ)) one
      simpa only [Nat.cast_mul] using le.trans (cap i)
    _ ≤ _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [← mul_div_assoc, div_le_div_iff₀ den (by positivity)]
      nlinarith [show 0 ≤ T*(h:ℝ)^2*P by positivity]

theorem digitProduct_ncard (red : R →+* K) {X Y : Set R} (rx : X.InjOn red) (ry : Y.InjOn red) (k : ℕ) :
    (digitProduct red X Y k).ncard = X.ncard * Y.ncard^k := by
  rw [digitProduct, ncard_univPi, Fin.prod_univ_succ]
  simp [rx.ncard_image, ry.ncard_image]

end Nikodym
