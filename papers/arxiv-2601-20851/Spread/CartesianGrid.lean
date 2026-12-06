import Spread.Spreadness
import Kakeya.Dehomogenize
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.Ideal.Quotient.Defs

/-! Example 3.2. The slice and cancellation argument generalizes the portfolio's
proof of Bukh–Chao Lemma 7 to arbitrary Cartesian subsets of equal cardinality. -/

namespace Spread
open Kakeya MvPolynomial
noncomputable section
variable {F : Type*} [Field F] {n : ℕ}

private theorem vanishes_slice (a : F) (p : Fin n → F) {r : ℕ}
    {f : Poly (Fin (n+1)) F} (h : Vanishes r (Fin.cons a p) f) :
    Vanishes r p ((specializeAt a) f) := by
  rw [vanishes_iff_mem] at h ⊢
  have hker : Ideal.map ((specializeAt a)) (RingHom.ker (eval (Fin.cons a p))) ≤
      RingHom.ker (eval p) := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro g hg
    change eval p ((specializeAt a) g) = 0
    exact (eval_specializeAt a p g).trans hg
  apply (Ideal.pow_right_mono hker r)
  rw [← Ideal.map_pow]
  exact Ideal.mem_map_of_mem _ h

private theorem slice_degree (a : F) (f : Poly (Fin (n+1)) F) :
    ((specializeAt a) f).totalDegree ≤ f.totalDegree := by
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

private def factors (n : ℕ) (A : Finset F) : Poly (Fin (n+1)) F :=
  ∏ a ∈ A, (X 0 - C a)

private theorem factors_dvd (A : Finset F) {f : Poly (Fin (n+1)) F}
    (h : ∀ a ∈ A, specializeAt a f = 0) : factors n A ∣ f := by
  classical
  apply Finset.prod_dvd_of_coprime
  · intro a _ b _ hab
    use C (b-a)⁻¹, -C (b-a)⁻¹
    have hc : (C ((b-a)⁻¹) : Poly (Fin (n+1)) F) * (C b - C a) = 1 := by
      rw [← map_sub, ← map_mul, inv_mul_cancel₀ (sub_ne_zero.mpr hab.symm), map_one]
    rw [← hc]
    ring
  · intro a ha
    let e := finSuccEquiv F n
    obtain ⟨t,ht⟩ := Polynomial.dvd_iff_isRoot.mpr (h a ha)
    use e.symm t
    apply e.injective
    rw [map_mul, e.apply_symm_apply]
    simpa [e, finSuccEquiv_apply] using ht

private theorem factors_degree (A : Finset F) :
    (factors n A).totalDegree = A.card := by
  classical
  have degree_one (a : F) : (X 0 - C a : Poly (Fin (n+1)) F).totalDegree = 1 := by
    rw [sub_eq_add_neg, ← map_neg, totalDegree_add_eq_left_of_totalDegree_lt (by simp)]
    simp
  have hn (a : F) : (X 0 - C a : Poly (Fin (n+1)) F) ≠ 0 := by
    intro h
    simpa [h] using degree_one a
  suffices H : ∀ s : Finset F, (∏ a ∈ s, (X 0 - C a : Poly (Fin (n+1)) F)).totalDegree =
      s.card by simpa [factors] using H A
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, totalDegree_mul_of_isDomain (hn a)
      (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hn i), degree_one, ih, Finset.card_insert_of_notMem ha]
    omega

private theorem cancel_factors {A : Finset F} (p : Fin (n+1) → F) (hp : p 0 ∈ A) {r : ℕ}
    {g : Poly (Fin (n+1)) F} (h : Vanishes (r+1) p (factors n A * g)) : Vanishes r p g := by
  classical
  let s := A.erase (p 0)
  let b : Poly (Fin (n+1)) F := ∏ a ∈ s, (X 0 - C a)
  have hsplit : factors n A = (X 0 - C (p 0)) * b :=
    (Finset.mul_prod_erase A (fun a : F ↦ X 0 - C a) hp).symm
  have hb : eval p b ≠ 0 := by
    dsimp [b]
    rw [map_prod]
    apply Finset.prod_ne_zero_iff.mpr
    intro a ha
    simpa using sub_ne_zero.mpr (Finset.ne_of_mem_erase ha).symm
  apply cancel_linear p
  apply cancel_nonvanishing hb
  rwa [hsplit, mul_right_comm, mul_comm _ b] at h

/-- The equal-size Cartesian grid Schwartz–Zippel bound. -/
theorem cartesian_zero {r a : ℕ} (A : Fin n → Finset F) (size : ∀ i, (A i).card=a)
    (f : Poly (Fin n) F) (hvan : ∀ p, (∀ i, p i ∈ A i) → Vanishes r p f)
    (hdeg : f.totalDegree < r*a) : f=0 := by
  classical
  induction r generalizing n with
  | zero => simp at hdeg
  | succ r ih =>
    induction n with
    | zero =>
      have hv := hvan (fun i ↦ Fin.elim0 i) (fun i => Fin.elim0 i) 0 (by simp)
      rw [eval_hasse] at hv
      rw [f.eq_C_of_isEmpty] at hv ⊢
      simpa [shift] using hv
    | succ n ihDim =>
      by_contra hf
      have hs (x : F) (hx : x∈A 0) : specializeAt x f=0 := by
        apply ihDim (fun i => A i.succ) (fun i => size i.succ) _ _ ((slice_degree x f).trans_lt hdeg)
        intro p hp
        apply vanishes_slice x p
        apply hvan
        intro j
        exact Fin.cases (by simpa using hx) (fun i => by simpa using hp i) j
      obtain ⟨g,hg⟩ := factors_dvd (A 0) hs
      have hg0 : g≠0 := by rintro rfl; simp [hg] at hf
      have hprod : factors n (A 0) ≠ 0 := by rintro h; simp [hg,h] at hf
      have hd : f.totalDegree=a+g.totalDegree := by
        rw [hg,totalDegree_mul_of_isDomain hprod hg0,factors_degree,size]
      rw [hd,Nat.succ_mul] at hdeg
      exact hg0 (ih A size g (fun p hp => cancel_factors p (hp 0) (hg ▸ hvan p hp)) (by omega))

abbrev GridPoints (A : Fin n → Finset F) := (i : Fin n) → ↥(A i)

omit [Field F] in
/-- The product has a^n distinct positions, represented once each. -/
theorem cartesian_card (A : Fin n → Finset F) {a : ℕ} (size : ∀ i, (A i).card=a) :
    Fintype.card (GridPoints A)=a^n := by
  simp [GridPoints,Fintype.card_pi,size]

theorem cartesian_points_spread (hn : 0<n) (A : Fin n → Finset F) {a : ℕ}
    (size : ∀ i, (A i).card=a) : PointsSpread (fun p : GridPoints A => fun i => (p i).val) := by
  intro ε hε
  refine ⟨0,?_⟩
  intro r hr f hdeg hvan
  have root : (Fintype.card (GridPoints A):ℝ)^(1/(n:ℝ)) = a := by
    rw [cartesian_card A size,Nat.cast_pow,one_div]
    exact Real.pow_rpow_inv_natCast (Nat.cast_nonneg a) hn.ne'
  rw [root] at hdeg
  apply cartesian_zero A size f
  · intro p hp
    exact hvan (fun i => ⟨p i,hp i⟩)
  · have prod := mul_nonneg (Nat.cast_nonneg (α:=ℝ) a) (Nat.cast_nonneg (α:=ℝ) r)
    have h : (f.totalDegree:ℝ)<(r:ℝ)*a := by nlinarith only [hdeg, mul_nonneg hε.le prod]
    exact_mod_cast h

end
end Spread
