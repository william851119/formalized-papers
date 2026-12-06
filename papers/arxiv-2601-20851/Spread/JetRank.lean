import Spread.RealConditions

namespace Spread
open Kakeya MvPolynomial
open scoped Classical
noncomputable section
variable {F : Type*} [Field F] {s : ℕ}

/-- The Taylor quotient imposing only the common order-U jet. -/
def pointJet (U : ℕ) (p : Fin (s+1) → F) :
    Poly (Fin (s+1)) F →ₗ[F] (↥(boundedExponents (s+1) (U-1)) → F) :=
  LinearMap.pi fun a => (MvPolynomial.aeval p).toLinearMap.comp (hasse a.val)

theorem pointJet_vanishes (U : ℕ) (hU : 0<U) (p : Fin (s+1) → F) (f : Poly (Fin (s+1)) F) :
    f ∈ (pointJet U p).ker ↔ Vanishes U p f := by
  constructor
  · intro h a ha
    exact congrFun (LinearMap.mem_ker.mp h) ⟨a,mem_boundedExponents.mpr (by omega)⟩
  · intro h
    apply LinearMap.mem_ker.mpr
    funext a
    have := mem_boundedExponents.mp a.property
    exact h a.val (by omega)

theorem pointJet_surjective (U : ℕ) (p : Fin (s+1) → F) : Function.Surjective (pointJet U p) := by
  intro y
  let S := boundedExponents (s+1) (U-1)
  refine ⟨(shift p).symm (∑ a : ↥S, monomial a.val (y a)),?_⟩
  funext b
  change eval p (hasse b.val _) = y b
  rw [eval_hasse,AlgEquiv.apply_symm_apply,coeff_sum]
  simp only [coeff_monomial, Subtype.coe_inj]
  simp

/-- Equation (4.3), before its leading coefficient is taken. -/
theorem common_jet_codimension (U : ℕ) (hU : 0<U) (p : Fin (s+1) → F) :
    Module.finrank F (Poly (Fin (s+1)) F ⧸ (pointJet U p).ker) = (U+s).choose (s+1) := by
  rw [((pointJet U p).quotKerEquivOfSurjective (pointJet_surjective U p)).finrank_eq]
  simp [card_boundedExponents,show U-1+(s+1)=U+s by omega]

theorem common_jet_limit {u : ℝ} (hu : 0<u) (p : Fin (s+1) → F) :
    Filter.Tendsto (fun n : ℕ => (Module.finrank F (Poly (Fin (s+1)) F ⧸
      (pointJet (threshold u n) p).ker):ℝ)/(n:ℝ)^(s+1)) Filter.atTop
      (nhds (u^(s+1)/(s+1).factorial)) := by
  apply (choose_limit (threshold u) (threshold_limit hu.le) (s+1)).congr'
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hU : 0<threshold u n := Nat.ceil_pos.mpr (mul_pos hu (by exact_mod_cast hn))
  rw [common_jet_codimension _ hU,show threshold u n+(s+1)-1=threshold u n+s by omega]

end
end Spread
