import Nikodym.TangentJets
import Nikodym.SparsePolynomial

/-! The special fiber can be reducible. A single component of sufficient
dimension supplies the independent restrictions used in the jet bound. -/
namespace Nikodym
open MvPolynomial

theorem hilbert_samuel_from_tangent_component {E : Type*} [Field E] {d r : ℕ}
    (V : Set (Fin d → E)) (p : Fin d → E) (P : Ideal (GridPolynomial E d)) [P.IsPrime]
    (fiber : vanishingIdeal (tangentCone V p) ≤ P)
    (dim : (r : Cardinal) ≤ Algebra.trdeg E (GridPolynomial E d ⧸ P))
    (n : ℕ) (hn : 0 < n) :
    (n+r-1).choose r ≤ hilbertSamuelNat (vanishingIdeal V) p n := by
  obtain ⟨j,hj⟩ := exists_independent_coordinates P r dim
  apply hilbert_samuel_from_tangent_coordinates V p j _ n hn
  intro f hf
  have hm : rename j f ∈ vanishingIdeal (tangentCone V p) := by
    apply mem_vanishingIdeal.mpr
    simpa only [eval_rename] using hf
  have he : (Ideal.Quotient.mkₐ E P).comp (rename j) =
      aeval (fun b : Fin r => Ideal.Quotient.mk P (X (j b))) := by
    ext i
    simp
  apply (algebraicIndependent_iff_injective_aeval.mp hj)
  rw [map_zero, ← he]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (fiber hm)

end Nikodym
