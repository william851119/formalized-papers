import ConvexHoles.BinaryTower
import ConvexHoles.TowerUniformizer

namespace ConvexHoles.Tower
open scoped WithZero Classical
noncomputable section

theorem infinity_onto (k : ℕ) : Function.Surjective (level k).infinity := by
  apply valuation_onto (u:=(level k).x⁻¹)
  rw [map_inv₀,(level k).simple,WithZero.exp_neg]

/-- The selected degree-two places are normalized discrete valuations.
The F₂-linear coefficients detect vanishing to every prescribed order. -/
theorem normalized_quadratic_places (k : ℕ) :
    let K := (level (k+1)).carrier
    ∃ v : Branch k → Valuation K ℤᵐ⁰,
      Function.Injective (fun b => (v b).valuationSubring) ∧
      Nat.card (Branch k) = 3*2^k ∧
      ∀ b, Function.Surjective (v b) ∧ IsDiscreteValuationRing (v b).valuationSubring ∧
        (v b).valuationSubring ≠ (level (k+1)).infinity.valuationSubring ∧
        Nonempty (IsLocalRing.ResidueField (v b).valuationSubring ≃+* Constants) ∧
        ∃ c : ℕ → K →ₗ[ZMod 2] Constants, ∀ x ∈ (v b).valuationSubring, ∀ m : ℕ,
          (∀ j : Fin m, c j x = 0) ↔ v b x ≤ WithZero.exp (-(m:ℤ)) := by
  let S := level (k+1)
  letI : Fintype Constants := Fintype.ofFinite _
  obtain ⟨z,hz⟩ := Finset.card_pos.mp (show 0<roots.card by rw [card_roots]; decide)
  let a (b : Branch k) := chooseFirst (⟨z,hz⟩ : ↥roots) b
  let f (b : Branch k) := S.split.atBranch (a b)
  obtain ⟨inj,res⟩ := S.generators.quadratic_places ⟨z,hz⟩
  refine ⟨fun b => discreteAt (f b),?_,by rw [Nat.card_eq_fintype_card,card_branches],?_⟩
  · intro b d e
    exact inj (by simpa only [discreteAt_ring] using e)
  · intro b
    have onto := valuation_onto (S.generators.uniformizer (a b))
    refine ⟨onto,dvr_of_onto onto,?_,by rw [discreteAt_ring]; exact res b,?_⟩
    · have regular : S.x ∈ place (f b) := (mem_place_iff _ _).mpr ⟨_,S.split.coordinate _⟩
      rw [←discreteAt_ring] at regular
      intro e
      rw [e,Valuation.mem_valuationSubring_iff,S.simple] at regular
      exact (not_le.mpr (by simpa using
        WithZero.exp_lt_exp.mpr (show (0:ℤ)<1 by decide))) regular
    · refine ⟨nativeCoeff (f b),fun x hx m => nativeCoeff_vanish_iff ?_ m⟩
      rwa [discreteAt_ring] at hx

end
end ConvexHoles.Tower
