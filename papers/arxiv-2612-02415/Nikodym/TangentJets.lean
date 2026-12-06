import Nikodym.TangentFamily
import Nikodym.MonomialDimension
import Mathlib.Algebra.Polynomial.Degree.TrailingDegree

/-! Independence on the tangent cone gives the local jet bound in Lemma 2.7. -/
namespace Nikodym
noncomputable section
open MvPolynomial
variable {E : Type*} [Field E] {d r : ℕ}

theorem centered_jet_kernel (V : Set (Fin d → E)) (p : Fin d → E) (j : Fin r → Fin d)
    (independent : ∀ f : GridPolynomial E r,
      (∀ v ∈ tangentCone V p, eval (v ∘ j) f = 0) → f = 0)
    {f : GridPolynomial E r} {n : ℕ} (deg : f.totalDegree < n)
    (mem : centeredCoordinates p j f ∈ localJetIdeal (vanishingIdeal V) p n) : f = 0 := by
  classical
  by_contra hne
  let G := scaleVariables f
  have hG : G ≠ 0 := fun h => hne (by rw [← eval_one_scale f]; change G.eval 1 = 0; rw [h]; simp)
  let k := G.natTrailingDegree
  have hkn : k < n := G.natTrailingDegree_le_natDegree.trans_lt ((degree_scale_le f).trans_lt deg)
  have leading : G.coeff k ≠ 0 := Polynomial.trailingCoeff_nonzero_iff_nonzero.mpr hG
  obtain ⟨A,hA⟩ : Polynomial.X ^ k ∣ G :=
    Polynomial.X_pow_dvd_iff.mpr fun _ hi => Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hi
  have hAc : A.coeff 0 ≠ 0 := by
    have he := Polynomial.coeff_X_pow_mul A k 0
    rw [← hA, zero_add] at he
    exact he ▸ leading
  obtain ⟨h,hh,g,hg,hadd⟩ := Submodule.mem_sup.mp mem
  obtain ⟨B,hB⟩ := jet_dvd_deformation p n hh
  let L := A.map (rename j).toRingHom - Polynomial.X^(n-k)*B
  have hgdef : deformation p g = Polynomial.X^k * L := by
    have hsum := congrArg (deformation p) hadd
    rw [map_add, hB, deformation_centered] at hsum
    change _ = G.map (rename j).toRingHom at hsum
    rw [hA, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X] at hsum
    have hcombine : Polynomial.X^k * (Polynomial.X^(n-k)*B) = Polynomial.X^n*B := by
      rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hkn.le]
    rw [show Polynomial.X^k * L = Polynomial.X^k * A.map (rename j).toRingHom - Polynomial.X^n*B by
      dsimp only [L]; rw [mul_sub, hcombine]]
    exact eq_sub_of_add_eq' hsum
  have hz (t : E) (ht : t ≠ 0) (v : Fin d → E) (hv : linePoint p v t ∈ V) :
      familyEval t v L = 0 := by
    have eq := (eval_deformation p v g t).trans (mem_vanishingIdeal.mp hg _ hv)
    rw [hgdef, map_mul, map_pow] at eq
    have hx : familyEval t v Polynomial.X = t := by simp [familyEval]
    rw [hx] at eq
    exact (mul_eq_zero.mp eq).resolve_left (pow_ne_zero _ ht)
  apply hAc
  apply independent
  intro v hv
  have h0 := hv L hz
  have hx : familyEval 0 v Polynomial.X = 0 := by simp [familyEval]
  dsimp only [L] at h0
  rw [map_sub, map_mul, map_pow, hx, zero_pow (by omega : n-k ≠ 0), zero_mul, sub_zero] at h0
  change ((A.map (rename j).toRingHom).map (eval v)).eval 0 = 0 at h0
  rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map, Polynomial.coeff_map] at h0
  exact (eval_rename j v (A.coeff 0)) ▸ h0

theorem hilbert_samuel_from_tangent_coordinates (V : Set (Fin d → E)) (p : Fin d → E)
    (j : Fin r → Fin d)
    (independent : ∀ f : GridPolynomial E r,
      (∀ v ∈ tangentCone V p, eval (v ∘ j) f = 0) → f = 0) (n : ℕ) (hn : 0 < n) :
    (n+r-1).choose r ≤ hilbertSamuelNat (vanishingIdeal V) p n := by
  let J := localJetIdeal (vanishingIdeal V) p n
  let ψ := ((Ideal.Quotient.mkₐ E J).comp (centeredCoordinates p j)).toLinearMap
  let ϕ := ψ.comp (restrictTotalDegree (Fin r) E (n-1)).subtype
  have hj : Function.Injective ϕ := by
    apply (injective_iff_map_eq_zero _).mpr
    intro f hf
    apply Subtype.ext
    apply centered_jet_kernel V p j independent (n := n)
    · have he := (mem_restrictTotalDegree _ _ _).mp f.property
      omega
    · exact Ideal.Quotient.eq_zero_iff_mem.mp hf
  haveI := finite_local_jet (vanishingIdeal V) p n
  have hb := LinearMap.finrank_le_finrank_of_injective hj
  rw [finrank_degree_bound, show n-1+r=n+r-1 by omega] at hb
  exact hb

end
end Nikodym
