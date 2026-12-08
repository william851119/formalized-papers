import TightJoints.Structural.AffinePull
import KKEntropy.Joints.Multiplicity

namespace TightJoints.Lines
open KKEntropy.Joints TightJoints.Structural Kakeya MvPolynomial Finset
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] {d : ℕ}
abbrev Vector (d : ℕ) (K : Type*) := Fin d → K

/-- Multiplicity at a line in Definition 2.2, expressed at each finite threshold. -/
def VanishesOnLine (p v : Vector d K) (m : ℕ) (f : Poly (Fin d) K) : Prop :=
  ∀ i : Fin d →₀ ℕ, i.degree < m → lineRestriction p v (hasse i f) = 0

private abbrev TaylorRing (d : ℕ) (K : Type*) [Field K] := Poly (Fin d) (Polynomial K)
private def jets (p v : Vector d K) : Poly (Fin d) K →+* TaylorRing d K :=
  (MvPolynomial.map (lineRestriction p v)).comp expansion.toRingHom

private theorem jets_C (p v : Vector d K) (a : K) : jets p v (C a) = C (Polynomial.C a) := by
  simp [jets, expansion,lineRestriction]

private theorem jets_X (p v : Vector d K) (i : Fin d) :
    jets p v (X i) = C (lineRestriction p v (X i)) + X i := by simp [jets,expansion]

private theorem line_order (p v : Vector d K) (m : ℕ) (f : Poly (Fin d) K) :
    VanishesOnLine p v m f ↔ jets p v f ∈ idealOfVars (Fin d) (Polynomial K) ^ m := by
  rw [mem_pow_idealOfVars_iff']
  simp only [jets,RingHom.comp_apply,coeff_map]
  rfl

private theorem linear_formula (A : AffineChart K d) (x : Vector d K) (i : Fin d) :
    A.linear x i = ∑ j, A.linear (axis j) i * x j := by
  have whole : ∑ j, x j • (axis j : Fin d → K) = x := by
    funext j
    simp [axis,Finset.sum_apply,Pi.single_apply,Pi.smul_apply]
  have linear := congrArg (fun y => A.linear y i) whole
  simpa only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_comm] using linear.symm

private theorem linear_at (A : AffineChart K d) (p : Vector d K) (i : Fin d) :
    A p i = A 0 i + ∑ j, A.linear (axis j) i * p j := by
  have aff := congrFun (A.toAffineMap.map_vadd (0 : Fin d → K) p) i
  change A (p+0) i = A.linear p i + A 0 i at aff
  rw [add_zero,linear_formula,add_comm] at aff
  exact aff

private theorem restrict_X (p v : Vector d K) (i : Fin d) :
    lineRestriction p v (X i) = Polynomial.C (p i) + Polynomial.X * Polynomial.C (v i) := by
  simp [lineRestriction]

private theorem restrict_pull_X (A : AffineChart K d) (p v : Vector d K) (i : Fin d) :
    lineRestriction p v (pull A (X i)) = lineRestriction (A p) (A.linear v) (X i) := by
  rw [pull_X,restrict_X,linear_at A p i,linear_formula A v i]
  simp only [map_add,map_sum,map_mul,restrict_X,mul_add,sum_add_distrib,mul_sum]
  simp only [lineRestriction,eval₂Hom_C]
  rw [add_assoc]
  congr 1
  congr 1
  exact sum_congr rfl (fun _ _ => by ring)

theorem restrict_pull (A : AffineChart K d) (p v : Vector d K) (f : Poly (Fin d) K) :
    lineRestriction p v (pull A f) = lineRestriction (A p) (A.linear v) f := by
  have eq : (lineRestriction p v).comp (pull A).toRingEquiv.toRingHom =
      lineRestriction (A p) (A.linear v) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      change lineRestriction p v (pull A (algebraMap K _ c)) = _
      rw [AlgEquiv.commutes,algebraMap_eq]
      simp [lineRestriction]
    · exact restrict_pull_X A p v
  exact DFunLike.congr_fun eq f

private def increments (A : AffineChart K d) : TaylorRing d K →ₐ[Polynomial K] TaylorRing d K :=
  aeval fun i => ∑ j, C (Polynomial.C (A.linear (axis j) i)) * X j

private theorem jets_pull (A : AffineChart K d) (p v : Vector d K) (f : Poly (Fin d) K) :
    jets p v (pull A f) = increments A (jets (A p) (A.linear v) f) := by
  have comp : (jets p v).comp (pull A).toRingEquiv.toRingHom =
      (increments A).toRingHom.comp (jets (A p) (A.linear v)) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      change jets p v (pull A (algebraMap K _ c)) = increments A (jets _ _ (C c))
      rw [AlgEquiv.commutes,algebraMap_eq,jets_C,jets_C]
      simp only [increments,aeval_C]
      rfl
    · intro i
      change jets p v (pull A (X i)) = increments A (jets _ _ (X i))
      rw [jets_X,←restrict_pull_X A p v i,pull_X]
      simp only [increments,map_add,map_sum,map_mul,jets_C,jets_X,aeval_X,aeval_C,
        mul_add,sum_add_distrib]
      simp only [lineRestriction,eval₂Hom_C,algebraMap_eq]
      ring
  exact DFunLike.congr_fun comp f

private theorem order_pull (A : AffineChart K d) (p v : Vector d K) (m : ℕ) (f : Poly (Fin d) K)
    (h : VanishesOnLine (A p) (A.linear v) m f) : VanishesOnLine p v m (pull A f) := by
  let I := idealOfVars (Fin d) (Polynomial K)
  have stable : I.map (increments A).toRingHom ≤ I := by
    rw [Ideal.map_le_iff_le_comap]
    apply Ideal.span_le.mpr
    rintro _ ⟨j,rfl⟩
    change increments A (X j) ∈ I
    simp only [increments,aeval_X]
    exact I.sum_mem fun i _ => I.mul_mem_left _ (Ideal.subset_span ⟨i,rfl⟩)
  rw [line_order,jets_pull]
  have member := Ideal.mem_map_of_mem (increments A).toRingHom ((line_order ..).mp h)
  rw [Ideal.map_pow] at member
  exact Ideal.pow_right_mono stable m member

/-- Proposition 2.4 on lines, with restriction taken as a polynomial in the
line parameter, including over finite fields. -/
theorem proposition2_4_line (A : AffineChart K d) (p v : Vector d K) (m : ℕ) (f : Poly (Fin d) K) :
    VanishesOnLine p v m (pull A f) ↔ VanishesOnLine (A p) (A.linear v) m f := by
  refine ⟨fun h => ?_, order_pull A p v m f⟩
  have orig : VanishesOnLine (A.symm (A p)) (A.symm.linear (A.linear v)) m (pull A f) := by
    change VanishesOnLine (A.symm (A p)) (A.linear.symm (A.linear v)) m (pull A f)
    simpa only [AffineEquiv.symm_apply_apply,LinearEquiv.symm_apply_apply] using h
  have back := order_pull A.symm (A p) (A.linear v) m (pull A f) orig
  change VanishesOnLine _ _ _ ((pull A).symm (pull A f)) at back
  simpa only [AlgEquiv.symm_apply_apply] using back

end
end TightJoints.Lines
