import TightJoints.Curves.PointIdeal
import Mathlib.LinearAlgebra.Dual.Lemmas

namespace TightJoints.Curves.Curve

open Module Finset MvPolynomial
noncomputable section
variable {d : ℕ} {K : Type*} [Field K] (C : Curve d K) (p : Point d K) (hp : C.On p)

/-- The coordinate displacement from a marked point, in its coordinate ring. -/
def displacement (i : Fin d) : C.Ring := C.restrict (X i - MvPolynomial.C (p i))

theorem displacement_mem (i : Fin d) : C.displacement p i ∈ C.pointIdeal p hp := by
  change eval p (X i - MvPolynomial.C (p i)) = 0
  simp

theorem pointIdeal_eq_span : C.pointIdeal p hp = Ideal.span (Set.range (C.displacement p)) := by
  apply le_antisymm _ (Ideal.span_le.mpr (Set.range_subset_iff.mpr (C.displacement_mem p hp)))
  let φ := C.restrict.comp (Kakeya.shift p).symm.toAlgHom
  have gen (i : Fin d) : φ (X i) = C.displacement p i := by simp [φ, Kakeya.shift, displacement]
  have le : idealOfVars (Fin d) K ≤ (Ideal.span (Set.range (C.displacement p))).comap φ.toRingHom := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact Ideal.mem_comap.mpr ((gen i).symm ▸ Ideal.subset_span (Set.mem_range_self i))
  intro x hx
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mkₐ_surjective K C.ideal x
  have hf : Kakeya.shift p f ∈ idealOfVars (Fin d) K := by
    rw [← Kakeya.shift_point_ideal p]
    exact Ideal.mem_map_of_mem _ (show f ∈ RingHom.ker (eval p) from hx)
  simpa [φ] using (le hf : φ (Kakeya.shift p f) ∈ _)

abbrev FirstRing := C.Ring ⧸ C.pointIdeal p hp ^ 2
abbrev firstQuotient := Ideal.Quotient.mkₐ K (C.pointIdeal p hp ^ 2)

def difference (f : Ambient d K) : C.Ring :=
  C.restrict f - algebraMap K C.Ring (eval p f)

private theorem difference_mem (f : Ambient d K) : C.difference p f ∈ C.pointIdeal p hp := by
  change C.evalAt p hp _ = 0
  rw [difference, map_sub, evalAt_restrict, AlgHom.commutes]
  simp

private theorem difference_mul (f g : Ambient d K) :
    C.firstQuotient p hp (C.difference p (f*g)) =
      eval p g • C.firstQuotient p hp (C.difference p f) +
      eval p f • C.firstQuotient p hp (C.difference p g) := by
  let π := C.firstQuotient p hp
  have zero : π (C.difference p f * C.difference p g) = 0 := by
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    rw [pow_two]
    exact Ideal.mul_mem_mul (C.difference_mem p hp f) (C.difference_mem p hp g)
  have eq : C.difference p (f*g) = C.difference p f * C.difference p g +
      eval p g • C.difference p f + eval p f • C.difference p g := by
    rw [Algebra.smul_def (eval p g) (C.difference p f), Algebra.smul_def (eval p f) (C.difference p g)]
    simp only [difference, map_mul]
    ring
  change π _ = _
  rw [eq, map_add, map_add, zero, zero_add, map_smul, map_smul]

/-- Linear functionals on first-order coordinate increments give ordinary
Zariski tangent vectors. This calculation uses the square-zero ideal only. -/
theorem differential_via_first (L : C.FirstRing p hp →ₗ[K] K) (f : Ambient d K) :
    L (C.firstQuotient p hp (C.difference p f)) =
      ∑ i, eval p (pderiv i f) * L (C.firstQuotient p hp (C.displacement p i)) := by
  classical
  induction f using MvPolynomial.induction_on with
  | C a => simp [difference, Ideal.Quotient.mkₐ_eq_mk]
  | add f g hf hg =>
    have delta : C.difference p (f+g) = C.difference p f + C.difference p g := by
      simp [difference]; abel
    rw [delta, map_add, map_add, hf, hg, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    simp [add_mul]
  | mul_X f j hf =>
    rw [C.difference_mul p hp, map_add, map_smul, map_smul, hf]
    have coord : C.difference p (X j) = C.displacement p j := by
      simp only [difference, displacement, eval_X, map_sub]
      rfl
    let v (i : Fin d) := L (C.firstQuotient p hp (C.displacement p i))
    simp only [eval_X, smul_eq_mul]
    change p j * (∑ i, eval p (pderiv i f) * v i) +
      eval p f * L (C.firstQuotient p hp (C.difference p (X j))) = _
    rw [coord]
    have rule (i : Fin d) : eval p (pderiv i (f * X j)) * v i =
        p j * (eval p (pderiv i f) * v i) + (if i=j then eval p f * v j else 0) := by
      by_cases eq : i=j
      · subst i; simp [Derivation.leibniz, smul_eq_mul]; ring
      · simp [Derivation.leibniz, smul_eq_mul, pderiv_X_of_ne (Ne.symm eq), eq]
        ring
    change _ = ∑ i, eval p (pderiv i (f * X j)) * v i
    simp_rw [rule]
    rw [sum_add_distrib, ← mul_sum]
    simp [v]

private theorem tangent_of_first (L : C.FirstRing p hp →ₗ[K] K) :
    (fun i => L (C.firstQuotient p hp (C.displacement p i))) ∈ C.tangent p := by
  intro f hf
  have diff : C.difference p f = 0 := by
    simp [difference, show C.restrict f = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr hf, hp f hf]
  simpa only [diff, map_zero, mul_comm] using (C.differential_via_first p hp L f).symm

/-- At a regular point, every coordinate displacement agrees to first order
with its tangent component times one local parameter. -/
theorem regular_parameter {v : Point d K} (regular : C.Regular p) (tangent : v ∈ C.tangent p)
    (nz : v ≠ 0) : ∃ u ∈ C.pointIdeal p hp, ∀ i : Fin d,
      C.displacement p i - v i • u ∈ C.pointIdeal p hp ^ 2 := by
  classical
  obtain ⟨j, hj⟩ : ∃ j, v j ≠ 0 := by contrapose! nz; exact funext nz
  let u := (v j)⁻¹ • C.displacement p j
  refine ⟨u, ((C.pointIdeal p hp).restrictScalars K).smul_mem _ (C.displacement_mem p hp j), ?_⟩
  intro i
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  by_contra different
  obtain ⟨L, nonzero⟩ := Module.Projective.exists_dual_ne_zero K different
  let w (k : Fin d) := L (C.firstQuotient p hp (C.displacement p k))
  have wmem : w ∈ C.tangent p := C.tangent_of_first p hp L
  obtain ⟨c, eq⟩ := exists_smul_eq_of_finrank_eq_one regular.2
    (x := (⟨v, tangent⟩ : C.tangent p)) (fun z => nz (congrArg Subtype.val z)) ⟨w, wmem⟩
  have wc (k : Fin d) : w k = c * v k := (congrFun (congrArg Subtype.val eq) k).symm
  apply nonzero
  change L (C.firstQuotient p hp (C.displacement p i - v i • u)) = 0
  simp only [u, map_sub, map_smul, smul_eq_mul, ← show ∀ k, w k =
    L (C.firstQuotient p hp (C.displacement p k)) from fun _ => rfl, wc]
  field_simp
  ring

theorem generated_by_parameter {v : Point d K} {u : C.Ring}
    (leading : ∀ i : Fin d, C.displacement p i - v i • u ∈ C.pointIdeal p hp ^ 2) :
    C.pointIdeal p hp ≤ Ideal.span {u} ⊔ C.pointIdeal p hp ^ 2 := by
  conv_lhs => rw [C.pointIdeal_eq_span p hp]
  apply Ideal.span_le.mpr
  rintro _ ⟨i, rfl⟩
  apply Submodule.mem_sup.mpr
  refine ⟨v i • u, ((Ideal.span {u}).restrictScalars K).smul_mem _ (Ideal.mem_span_singleton_self _),
    _, leading i, ?_⟩
  abel

end
end TightJoints.Curves.Curve
