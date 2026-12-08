import TightJoints.Curves.Cotangent
import TightJoints.Curves.ParameterPowers
import TightJoints.Curves.LeadingMonomial
import Kakeya.IndexCounts
import Mathlib.RingTheory.Ideal.Quotient.Noetherian

namespace TightJoints.Curves.Curve

open MvPolynomial Module Finset
noncomputable section
variable {d : ℕ} {K : Type*} [Field K] (C : Curve d K) (p : Point d K)

theorem taylor_restrict (f : Ambient d K) :
    C.restrict f = ∑ b ∈ (Kakeya.shift p f).support,
      eval p (Kakeya.hasse b f) • monomialValue (C.displacement p) b := by
  classical
  let φ := C.restrict.comp (Kakeya.shift p).symm.toAlgHom
  have var (i : Fin d) : φ (X i) = C.displacement p i := by simp [φ, Kakeya.shift, displacement]
  have mono (b : Fin d →₀ ℕ) (z : K) :
      φ (monomial b z) = z • monomialValue (C.displacement p) b := by
    rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    rw [Algebra.smul_def z (monomialValue (C.displacement p) b)]
    simp only [map_mul, map_prod, map_pow, var, monomialValue]
    exact congrArg (· * ∏ j, C.displacement p j ^ b j) (φ.commutes z)
  calc
    _ = φ (Kakeya.shift p f) := by simp [φ]
    _ = _ := by
      conv_lhs => rw [(Kakeya.shift p f).as_sum, map_sum]
      apply sum_congr rfl
      intro b _
      rw [mono, Kakeya.eval_hasse]

/-- Coefficients of the corrected operator in ambient Hasse coordinates.
Its top part is the Hasse derivative in the given tangent direction. -/
structure DirectionalJet (v : Point d K) (a : ℕ) where
  weight : (Fin d →₀ ℕ) → K
  leading : ∀ b, b.degree = a → weight b = monomialValue v b
  localZero : ∀ f ∈ C.ideal,
    ∑ b ∈ Kakeya.boundedExponents d a, weight b * eval p (Kakeya.hasse b f) = 0

private theorem scalar_monomial (v : Point d K) (u : C.Ring) (b : Fin d →₀ ℕ) :
    monomialValue (fun i => v i • u) b = monomialValue v b • u ^ b.degree := by
  rw [Algebra.smul_def (monomialValue v b) (u ^ b.degree)]
  have scalar (i : Fin d) : v i • u = algebraMap K C.Ring (v i) * u := Algebra.smul_def (v i) u
  simp only [monomialValue, scalar, mul_pow, prod_mul_distrib, map_prod, map_pow,
    prod_pow_eq_pow_sum, Finsupp.degree_eq_sum]

/-- Definition 2.10 with the vanishing conclusion evaluated at the regular
point, as in Tidor–Yu–Zhao §4. No formal parametrization is assumed. -/
theorem exists_directionalJet (v : Point d K) (reg : C.Regular p) (tan : v ∈ C.tangent p)
    (nz : v ≠ 0) (a : ℕ) : Nonempty (C.DirectionalJet p v a) := by
  classical
  let m := C.pointIdeal p reg.1
  obtain ⟨u, hu, leading⟩ := C.regular_parameter p reg.1 reg tan nz
  have gen := C.generated_by_parameter p reg.1 leading
  have proper := (C.pointIdeal_maximal p reg.1).ne_top
  have alive := parameter_power_survives m proper (C.pointIdeal_nonzero p reg.1) hu gen a
  let q := Ideal.Quotient.mkₐ K (m^(a+1))
  have uq : q (u^a) ≠ 0 := fun eq => alive (Ideal.Quotient.eq_zero_iff_mem.mp eq)
  obtain ⟨L, norm⟩ := Projective.exists_dual_eq_one K uq
  let w (b : Fin d →₀ ℕ) := L (q (monomialValue (C.displacement p) b))
  have graded (b : Fin d →₀ ℕ) := monomial_leading m (C.displacement p) (fun i => v i • u)
    (C.displacement_mem p reg.1) (fun i => (m.restrictScalars K).smul_mem _ hu) leading b
  have top (b : Fin d →₀ ℕ) (hb : b.degree = a) : w b = monomialValue v b := by
    obtain ⟨_, _, err⟩ := graded b
    rw [C.scalar_monomial, hb] at err
    have eq : q (monomialValue (C.displacement p) b) = q (monomialValue v b • u^a) :=
      Ideal.Quotient.eq.mpr err
    simp only [w, eq, map_smul, norm, smul_eq_mul, mul_one]
  have high (b : Fin d →₀ ℕ) (hb : a < b.degree) : w b = 0 := by
    have mem := (Ideal.pow_le_pow_right (by omega : a+1 ≤ b.degree)) (graded b).1
    simp only [w, show q _ = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr mem, map_zero]
  refine ⟨⟨w, top, ?_⟩⟩
  intro f hf
  let c (b : Fin d →₀ ℕ) := eval p (Kakeya.hasse b f)
  let terms (b : Fin d →₀ ℕ) := w b * c b
  have sum0 : ∑ b ∈ (Kakeya.shift p f).support, terms b = 0 := by
    have eq := congrArg (fun x => L (q x)) (C.taylor_restrict p f)
    rw [show C.restrict f = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr hf] at eq
    simpa only [terms, w, c, map_sum, map_smul, map_zero, smul_eq_mul, mul_comm] using eq.symm
  have outside (b) (absent : b ∉ (Kakeya.shift p f).support) : terms b = 0 := by
    simp [terms, c, Kakeya.eval_hasse, notMem_support_iff.mp absent]
  change ∑ b ∈ Kakeya.boundedExponents d a, terms b = 0
  rw [← sum0]
  let B := Kakeya.boundedExponents d a
  let S := (Kakeya.shift p f).support
  calc
    ∑ b ∈ B, terms b = ∑ b ∈ B ∪ S, terms b := by
      apply sum_subset subset_union_left
      intro b _ absent
      have lt : a < b.degree := by simpa [B] using absent
      simp [terms, high b lt]
    _ = ∑ b ∈ S, terms b := (sum_subset subset_union_right fun b _ hb => outside b hb).symm

end
end TightJoints.Curves.Curve
