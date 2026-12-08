import HypergraphJoints.FlatRanks
import KKEntropy.Joints.Coordinates

namespace HypergraphJoints.PolynomialMethod
open KKEntropy.Questions.FlatCounts.Jets KKEntropy.Joints Kakeya MvPolynomial Finset Module
open TightJoints.SetTheory.Coordinate
open scoped Classical
noncomputable section
variable {K P : Type*} [Field K] {k d : ℕ}

private def residualPull (A : (Fin k→K) ≃ᵃ[K] (Fin k→K)) (x y : P→Fin k→K)
    (related : ∀q,y q=A (x q)) (v : P→ℕ) (n : ℕ) :
    residual y v n →ₗ[K] residual x v n where
  toFun f := ⟨⟨pull A f.val.val,fun _ h=>mem_boundedExponents.mpr
    ((le_totalDegree h).trans ((degree_pull ..).trans (degree f.val)))⟩,
    fun q=>(vanishes_pull A (x q) (v q) _).mpr (related q ▸ f.prop q)⟩
  map_add' _ _ := Subtype.ext (Subtype.ext (map_add ..))
  map_smul' _ _ := Subtype.ext (Subtype.ext (map_smul ..))

private theorem residual_invariant_le (A : (Fin k→K) ≃ᵃ[K] (Fin k→K)) (x y : P→Fin k→K)
    (related : ∀q,y q=A (x q)) (v : P→ℕ) (n : ℕ) :
    finrank K (residual y v n)≤finrank K (residual x v n) := by
  letI : Module.Finite K (KKEntropy.Questions.FlatCounts.Jets.Space K k n) := Module.Finite.of_basis
    (basisRestrictSupport K (boundedExponents k n : Set (Exponent k)))
  apply LinearMap.finrank_le_finrank_of_injective (f:=residualPull A x y related v n)
  intro f g eq
  exact Subtype.ext (Subtype.ext ((pull A).injective (congrArg (fun f=>f.val.val) eq)))

theorem residual_invariant (A : (Fin k→K) ≃ᵃ[K] (Fin k→K)) (x y : P→Fin k→K)
    (related : ∀q,y q=A (x q)) (v : P→ℕ) (n : ℕ) :
    finrank K (residual x v n)=finrank K (residual y v n) :=
  le_antisymm (residual_invariant_le A.symm y x (fun q=>by simp [related]) v n)
    (residual_invariant_le A x y related v n)

/-- The dimension of the priority layer is independent of the affine
coordinate system used to choose its Hasse derivatives. -/
theorem assigned_invariant [DecidableEq P] (A : (Fin k→K) ≃ᵃ[K] (Fin k→K)) (x y : P→Fin k→K)
    (related : ∀q,y q=A (x q)) (tag : P→ℕ) (a : P→ℤ) (n : ℕ) (p : P) :
    assigned x tag a n p=assigned y tag a n p := by
  simp only [assigned,increment,residual_invariant A x y related]

private theorem param_retract (M : Parameters K k d) {x} (h : x∈Set.range M.param) :
    M.param (M.retract x)=x := by obtain ⟨y,rfl⟩ := h; rw [M.left]

theorem chart_transition (M N : Parameters K k d) (same : Set.range M.param=Set.range N.param) :
    ∃ A : (Fin k→K) ≃ᵃ[K] (Fin k→K), ∀ x∈Set.range M.param,A (M.retract x)=N.retract x := by
  let f := N.retract.comp M.param
  let g := M.retract.comp N.param
  have left : Function.LeftInverse g f := by
    intro q
    change M.retract (N.param (N.retract (M.param q)))=q
    rw [param_retract N (same ▸ Set.mem_range_self q),M.left]
  have right : Function.RightInverse g f := by
    intro q
    change N.retract (M.param (M.retract (N.param q)))=q
    rw [param_retract M (same.symm ▸ Set.mem_range_self q),N.left]
  refine ⟨AffineEquiv.ofBijective (φ:=f) ⟨left.injective,right.surjective⟩,?_⟩
  intro x hx
  change N.retract (M.param (M.retract x))=N.retract x
  rw [param_retract M hx]

end
end HypergraphJoints.PolynomialMethod
