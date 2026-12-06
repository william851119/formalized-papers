import Kakeya.Hasse
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.Tactic.Ring

/-! Lemma 7. Restrict to coordinate hyperplanes and remove their product.
At each grid point precisely one of these factors reduces the multiplicity. -/

namespace Kakeya
open MvPolynomial
noncomputable section
variable {F : Type*} [Field F] {n : ℕ}

private def slice (a : F) : Poly (Fin (n+1)) F →+* Poly (Fin n) F :=
  (Polynomial.evalRingHom (C a)).comp (finSuccEquiv F n).toRingEquiv.toRingHom

private theorem eval_slice (a : F) (p : Fin n → F) :
    (eval p).comp (slice a) = eval (Fin.cons a p) := by
  apply MvPolynomial.ringHom_ext
  · intro c
    simp [slice, finSuccEquiv_apply]
  · intro j
    refine Fin.cases ?_ (fun i ↦ ?_) j <;> simp [slice, finSuccEquiv_X_zero, finSuccEquiv_X_succ]

private theorem vanishes_slice (a : F) (p : Fin n → F) {r : ℕ}
    {f : Poly (Fin (n+1)) F} (h : Vanishes r (Fin.cons a p) f) :
    Vanishes r p (slice a f) := by
  rw [vanishes_iff_mem] at h ⊢
  have hker : Ideal.map (slice a) (RingHom.ker (eval (Fin.cons a p))) ≤
      RingHom.ker (eval p) := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro g hg
    change eval p (slice a g) = 0
    exact (DFunLike.congr_fun (eval_slice a p) g).trans hg
  apply (Ideal.pow_right_mono hker r)
  rw [← Ideal.map_pow]
  exact Ideal.mem_map_of_mem _ h

private theorem slice_degree (a : F) (f : Poly (Fin (n+1)) F) :
    (slice a f).totalDegree ≤ f.totalDegree := by
  classical
  change ((finSuccEquiv F n f).eval (C a)).totalDegree ≤ _
  rw [Polynomial.eval_eq_sum, Polynomial.sum]
  apply totalDegree_finsetSum_le
  intro i hi
  have h := totalDegree_coeff_finSuccEquiv_add_le f i (Polynomial.mem_support_iff.mp hi)
  apply (totalDegree_mul _ _).trans
  rw [← C_pow, totalDegree_C, Nat.add_zero]
  omega

/-- A factor which is nonzero at the point is a unit in every jet quotient. -/
private theorem cancel_nonvanishing {σ : Type*} {p : σ → F} {r : ℕ}
    {b g : Poly σ F} (hb : eval p b ≠ 0) (h : Vanishes r p (b * g)) :
    Vanishes r p g := by
  rw [vanishes_iff_mem] at h ⊢
  let I := RingHom.ker (eval p)
  let π := Ideal.Quotient.mk (I ^ r)
  have hnil : IsNilpotent (π (b - C (eval p b))) := by
    refine ⟨r, ?_⟩
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    apply Ideal.pow_mem_pow
    simp [I, RingHom.mem_ker]
  have hunit : IsUnit (π (C (eval p b))) := ((isUnit_iff_ne_zero.mpr hb).map C).map π
  have hu := hnil.isUnit_add_right_of_commute hunit (Commute.all _ _)
  have hb' : IsUnit (π b) := by simpa [map_sub, add_comm] using hu
  apply (Ideal.Quotient.eq_zero_iff_mem).mp
  apply hb'.mul_right_eq_zero.mp
  rw [← map_mul]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr h

private theorem cancel_linear (p : Fin (n+1) → F) {r : ℕ} {g : Poly (Fin (n+1)) F}
    (h : Vanishes (r+1) p ((X 0 - C (p 0)) * g)) : Vanishes r p g := by
  intro i hi
  have H := h (Finsupp.single 0 1 + i) (by simp; omega)
  rw [eval_hasse, map_mul, map_sub] at H
  have he : shift p (X 0) - shift p (C (p 0)) = X 0 := by simp [shift]
  rw [he, coeff_X_mul] at H
  rwa [eval_hasse]

private def factors [Fintype F] (n : ℕ) : Poly (Fin (n+1)) F :=
  ∏ a : F, (X 0 - C a)

private theorem factors_dvd [Fintype F] {f : Poly (Fin (n+1)) F}
    (h : ∀ a, slice a f = 0) : factors n ∣ f := by
  classical
  apply Fintype.prod_dvd_of_coprime
  · intro a b hab
    use C (b-a)⁻¹, -C (b-a)⁻¹
    have hc : (C ((b-a)⁻¹) : Poly (Fin (n+1)) F) * (C b - C a) = 1 := by
      rw [← map_sub, ← map_mul, inv_mul_cancel₀ (sub_ne_zero.mpr hab.symm), map_one]
    rw [← hc]
    ring
  · intro a
    let e := finSuccEquiv F n
    obtain ⟨t,ht⟩ := Polynomial.dvd_iff_isRoot.mpr (h a)
    use e.symm t
    apply e.injective
    rw [map_mul, e.apply_symm_apply]
    simpa [e, finSuccEquiv_apply] using ht

private theorem factors_degree [Fintype F] :
    (factors (F := F) n).totalDegree = Fintype.card F := by
  classical
  have degree_one (a : F) : (X 0 - C a : Poly (Fin (n+1)) F).totalDegree = 1 := by
    rw [sub_eq_add_neg, ← map_neg, totalDegree_add_eq_left_of_totalDegree_lt (by simp)]
    simp
  have hn (a : F) : (X 0 - C a : Poly (Fin (n+1)) F) ≠ 0 := by
    intro h
    simpa [h] using degree_one a
  suffices H : ∀ s : Finset F, (∏ a ∈ s, (X 0 - C a : Poly (Fin (n+1)) F)).totalDegree =
      s.card by simpa [factors] using H Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, totalDegree_mul_of_isDomain (hn a)
      (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hn i), degree_one, ih, Finset.card_insert_of_notMem ha]
    omega

private theorem cancel_factors [Fintype F] (p : Fin (n+1) → F) {r : ℕ}
    {g : Poly (Fin (n+1)) F} (h : Vanishes (r+1) p (factors n * g)) : Vanishes r p g := by
  classical
  let s := Finset.univ.erase (p 0)
  let b : Poly (Fin (n+1)) F := ∏ a ∈ s, (X 0 - C a)
  have hsplit : factors (F := F) n = (X 0 - C (p 0)) * b :=
    (Finset.mul_prod_erase Finset.univ (fun a : F ↦ X 0 - C a) (Finset.mem_univ (p 0))).symm
  have hb : eval p b ≠ 0 := by
    dsimp [b]
    rw [map_prod]
    apply Finset.prod_ne_zero_iff.mpr
    intro a ha
    simpa using sub_ne_zero.mpr (Finset.ne_of_mem_erase ha).symm
  apply cancel_linear p
  apply cancel_nonvanishing hb
  rwa [hsplit, mul_right_comm, mul_comm _ b] at h

/-- Contrapositive of Lemma 7, including the empty list of variables. -/
theorem eq_zero_of_grid_vanishing [Fintype F] {r : ℕ} {f : Poly (Fin n) F}
    (hvan : ∀ p, Vanishes r p f) (hdeg : f.totalDegree < r * Fintype.card F) : f = 0 := by
  classical
  induction r generalizing n with
  | zero => simp at hdeg
  | succ r ih =>
    induction n with
    | zero =>
      have hv := hvan (fun i ↦ Fin.elim0 i) 0 (by simp)
      rw [eval_hasse] at hv
      rw [f.eq_C_of_isEmpty] at hv ⊢
      simpa [shift] using hv
    | succ n ihDim =>
      by_contra hf
      have hs (a : F) : slice a f = 0 := ihDim (fun p ↦ vanishes_slice a p
        (hvan (Fin.cons a p))) ((slice_degree a f).trans_lt hdeg)
      obtain ⟨g, hg⟩ := factors_dvd hs
      have hg0 : g ≠ 0 := by rintro rfl; simp [hg] at hf
      have hprod : factors (F := F) n ≠ 0 := by rintro h; simp [hg, h] at hf
      have hd : f.totalDegree = Fintype.card F + g.totalDegree := by
        rw [hg, totalDegree_mul_of_isDomain hprod hg0, factors_degree]
      rw [hd, Nat.succ_mul] at hdeg
      exact hg0 (ih (fun p ↦ cancel_factors p (hg ▸ hvan p)) (by omega))

/-- Lemma 7, generalized Schwartz–Zippel over the full finite-field grid. -/
theorem generalized_schwartz_zippel [Fintype F] {r : ℕ} {f : Poly (Fin n) F}
    (hf : f ≠ 0) (hvan : ∀ p, Vanishes r p f) : r * Fintype.card F ≤ f.totalDegree :=
  le_of_not_gt fun h ↦ hf (eq_zero_of_grid_vanishing hvan h)

end
end Kakeya
