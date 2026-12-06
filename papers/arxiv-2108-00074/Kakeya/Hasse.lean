import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Ideal.Maps

/-! Hasse derivatives, multiplicities and Taylor coefficients in §§2–3. -/

namespace Kakeya
open MvPolynomial
noncomputable section
variable {σ F : Type*} [Field F]

abbrev Poly (σ F : Type*) [CommSemiring F] := MvPolynomial σ F

/-- The outer variables are increments and the coefficient variables are base points. -/
def expansion : Poly σ F →ₐ[F] Poly σ (Poly σ F) :=
  aeval fun j ↦ C (X j) + X j

/-- Definition 4. Extracting the coefficient of the increment monomial gives
the polynomial-valued Hasse derivative, linearly in the input polynomial. -/
def hasse (i : σ →₀ ℕ) : Poly σ F →ₗ[F] Poly σ F :=
  ((lcoeff (R := Poly σ F) i).restrictScalars F).comp expansion.toLinearMap

theorem taylor_identity (f : Poly σ F) :
    expansion f = ∑ i ∈ (expansion f).support, monomial i (hasse i f) := (expansion f).as_sum

def shift (p : σ → F) : Poly σ F ≃ₐ[F] Poly σ F :=
  AlgEquiv.ofAlgHom (aeval fun j ↦ C (p j) + X j) (aeval fun j ↦ X j - C (p j))
    (by ext j; simp) (by ext j; simp)

theorem map_expansion (p : σ → F) (f : Poly σ F) :
    map (eval p) (expansion f) = shift p f := by
  have h : (map (eval p)).comp (expansion (σ := σ) (F := F)).toRingHom = (shift p).toRingEquiv.toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [expansion,shift,algebraMap_eq]
    · intro j
      simp [expansion,shift]
  exact DFunLike.congr_fun h f

theorem eval_hasse (p : σ → F) (i : σ →₀ ℕ) (f : Poly σ F) :
    eval p (hasse i f) = coeff i (shift p f) := by
  rw [← map_expansion,coeff_map]
  rfl

/-- Definition 5 in threshold form. The zero polynomial has every finite multiplicity. -/
def Vanishes (m : ℕ) (p : σ → F) (f : Poly σ F) :=
  ∀ i : σ →₀ ℕ, i.degree < m → eval p (hasse i f) = 0

theorem shift_point_ideal (p : σ → F) :
    (RingHom.ker (eval p)).map (shift p).toRingEquiv = idealOfVars σ F := by
  have e : constantCoeff.comp (shift p).toRingEquiv.toRingHom = eval p := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [shift]
    · intro j
      simp [shift]
  ext g
  obtain ⟨f,rfl⟩ := (shift p).surjective g
  change (shift p).toRingEquiv f ∈ Ideal.map (shift p).toRingEquiv (RingHom.ker (eval p)) ↔ _
  rw [Ideal.apply_mem_of_equiv_iff,RingHom.mem_ker,← e,RingHom.comp_apply]
  change constantCoeff (shift p f) = 0 ↔ shift p f ∈ idealOfVars σ F
  rw [← pow_one (idealOfVars σ F),mem_pow_idealOfVars_iff',constantCoeff_eq]
  constructor
  · intro h a ha
    simpa only [(Finsupp.degree_eq_zero_iff a).mp (by omega : a.degree=0)] using h
  · intro h
    exact h 0 (by simp)

theorem vanishes_iff_mem (m : ℕ) (p : σ → F) (f : Poly σ F) :
    Vanishes m p f ↔ f ∈ RingHom.ker (eval p)^m := by
  rw [← Ideal.apply_mem_of_equiv_iff (f := (shift p).toRingEquiv), Ideal.map_pow,shift_point_ideal,
    mem_pow_idealOfVars_iff']
  simp only [Vanishes,eval_hasse]
  rfl

/-- Proposition 6. Invertible algebraic changes of coordinates that transport
evaluation at p to evaluation at a preserve every multiplicity threshold. -/
theorem vanishes_change_coordinates (T : Poly σ F ≃ₐ[F] Poly σ F) (p a : σ → F)
    (compatible : (eval p).comp T.toRingEquiv.toRingHom = eval a)
    (m : ℕ) (f : Poly σ F) : Vanishes m p (T f) ↔ Vanishes m a f := by
  have h : (RingHom.ker (eval a)).map T.toRingEquiv = RingHom.ker (eval p) := by
    ext g
    obtain ⟨h,rfl⟩ := T.surjective g
    change T.toRingEquiv h ∈ Ideal.map T.toRingEquiv (RingHom.ker (eval a)) ↔ _
    rw [Ideal.apply_mem_of_equiv_iff]
    exact Iff.of_eq (congrArg (· = 0) (DFunLike.congr_fun compatible h).symm)
  rw [vanishes_iff_mem,vanishes_iff_mem,← h,← Ideal.map_pow]
  exact Ideal.apply_mem_of_equiv_iff

end
end Kakeya
