import Nikodym.MonomialDimension
import Nikodym.ProjectionPolynomials
import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-! Taylor expansion at a geometric point and truncation by total degree. -/

namespace Nikodym
open MvPolynomial
open scoped Classical
noncomputable section
variable {E : Type*} [Field E] {d : ℕ}

/-- In the new variables X, the polynomial is expressed as f(p+X). -/
def taylorShift (p : Fin d → E) : GridPolynomial E d ≃ₐ[E] GridPolynomial E d :=
  AlgEquiv.ofAlgHom
    (aeval fun i => X i + C (p i))
    (aeval fun i => X i - C (p i))
    (by ext i; simp)
    (by ext i; simp)

theorem shift_point_ideal (p : Fin d → E) :
    (RingHom.ker (eval p)).map (taylorShift p).toRingEquiv = idealOfVars (Fin d) E := by
  have constval : constantCoeff.comp (taylorShift p).toRingEquiv.toRingHom = eval p := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [taylorShift]
    · intro i
      simp [taylorShift]
  ext g
  obtain ⟨f,rfl⟩ := (taylorShift p).surjective g
  change (taylorShift p).toRingEquiv f ∈ Ideal.map (taylorShift p).toRingEquiv (RingHom.ker (eval p)) ↔ _
  rw [Ideal.apply_mem_of_equiv_iff, RingHom.mem_ker, ← constval, RingHom.comp_apply]
  change constantCoeff (taylorShift p f) = 0 ↔ taylorShift p f ∈ idealOfVars (Fin d) E
  rw [← pow_one (idealOfVars (Fin d) E), mem_pow_idealOfVars_iff', constantCoeff_eq]
  constructor
  · intro h a ha
    have zero := (Finsupp.degree_eq_zero_iff a).mp (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ ha))
    simpa only [zero] using h
  · intro h
    exact h 0 (by simp)

def taylorExpansion (p : Fin d → E) (n : ℕ) :
    GridPolynomial E d →ₗ[E] (restrictTotalDegree (Fin d) E (n-1)) :=
  let T : GridPolynomial E d →ₗ[E] GridPolynomial E d := (∑ k ∈ Finset.range n, homogeneousComponent k)
  (T.comp (taylorShift p).toLinearMap).codRestrict _ (fun f => by
    apply (mem_restrictTotalDegree ..).mpr
    change (T (taylorShift p f)).totalDegree ≤ n-1
    simp only [T, LinearMap.sum_apply]
    apply totalDegree_finsetSum_le
    intro k hk
    exact (homogeneousComponent_isHomogeneous k _).totalDegree_le.trans (by have := Finset.mem_range.mp hk; omega))

theorem coeff_taylorExpansion (p : Fin d → E) (n : ℕ) (f : GridPolynomial E d) (a : Fin d →₀ ℕ) :
    coeff a (taylorExpansion p n f).val = if a.degree < n then coeff a (taylorShift p f) else 0 := by
  change coeff a ((∑ k ∈ Finset.range n, (homogeneousComponent k : GridPolynomial E d →ₗ[E] GridPolynomial E d)) (taylorShift p f)) = _
  simp only [LinearMap.sum_apply, coeff_sum, coeff_homogeneousComponent]
  simp

theorem taylorExpansion_eq_zero_iff (p : Fin d → E) (n : ℕ) (f : GridPolynomial E d) :
    taylorExpansion p n f = 0 ↔ f ∈ RingHom.ker (eval p)^n := by
  have mapid : ((RingHom.ker (eval p))^n).map (taylorShift p).toRingEquiv =
      idealOfVars (Fin d) E ^ n := by rw [Ideal.map_pow, shift_point_ideal]
  rw [← Ideal.apply_mem_of_equiv_iff (f := (taylorShift p).toRingEquiv), mapid, mem_pow_idealOfVars_iff']
  constructor
  · intro hz a ha
    have h := congrArg (fun v : restrictTotalDegree (Fin d) E (n-1) => coeff a v.val) hz
    simpa [coeff_taylorExpansion, ha] using h
  · intro h
    apply Subtype.ext
    ext a
    rw [coeff_taylorExpansion]
    split_ifs with ha
    · exact (h a ha).trans (coeff_zero a).symm
    · exact (coeff_zero a).symm

theorem taylorExpansion_surjective (p : Fin d → E) (n : ℕ) (hn : 0<n) :
    Function.Surjective (taylorExpansion p n) := by
  intro g
  refine ⟨(taylorShift p).symm g.val, Subtype.ext ?_⟩
  ext a
  rw [coeff_taylorExpansion, AlgEquiv.apply_symm_apply]
  split_ifs with ha
  · rfl
  · symm
    apply notMem_support_iff.mp
    intro h
    have deg := (le_totalDegree h).trans ((mem_restrictTotalDegree ..).mp g.property)
    change a.degree ≤ n-1 at deg
    omega

theorem full_space_jet_dimension (p : Fin d → E) (n : ℕ) (hn : 0<n) :
    hilbertSamuelNat (⊥ : Ideal (GridPolynomial E d)) p n = (n+d-1).choose d := by
  let L := taylorExpansion p n
  have eq : L.ker = ((RingHom.ker (eval p))^n).restrictScalars E := by
    ext f
    exact taylorExpansion_eq_zero_iff p n f
  let e := L.quotKerEquivOfSurjective (taylorExpansion_surjective p n hn)
  have same : Module.finrank E (GridPolynomial E d ⧸ (RingHom.ker (eval p))^n) =
      Module.finrank E (restrictTotalDegree (Fin d) E (n-1)) := by
    exact (Submodule.quotEquivOfEq _ _ eq.symm).finrank_eq.trans e.finrank_eq
  unfold hilbertSamuelNat localJetIdeal
  rw [sup_bot_eq, same, finrank_degree_bound, show n-1+d = n+d-1 by omega]

end
end Nikodym
