import Spread.Spreadness
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Basis.VectorSpace

namespace Spread
open MvPolynomial Matrix
open scoped Classical
noncomputable section
variable {F : Type*} [Field F] {ι : Type*} [Fintype ι] {r : ℕ}

def universalJet (F : Type*) [Field F] (ι : Type*) (r n D : ℕ) :
    Matrix (ι × Indices r n) (Indices r D) (MvPolynomial (ι × Fin r) F) :=
  fun a m ↦ jetEntry (fun j ↦ X (a.1,j)) a.2.val m.val

omit [Fintype ι] in
theorem eval_universalJet {E : Type*} [Field E] (φ : F →+* E) (p : ι → Fin r → E) (n D : ℕ) :
    (universalJet F ι r n D).map (eval₂Hom φ (Function.uncurry p))=jetMatrix p n D := by
  ext a m
  simp [Matrix.map_apply,universalJet,jetMatrix,jetEntry,Function.uncurry]

theorem has_retraction {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n F) (inj : Function.Injective A.mulVec) : ∃ B : Matrix n m F, B*A=1 := by
  classical
  obtain ⟨b,hb⟩ := A.mulVecLin.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr inj)
  refine ⟨b.toMatrix',?_⟩
  have h:=congrArg LinearMap.toMatrix' hb
  simpa only [LinearMap.toMatrix'_comp,← Matrix.toLin'_apply',LinearMap.toMatrix'_toLin',
    LinearMap.toMatrix'_id] using h

private def retraction (p : ι → Fin r → F) (n D : ℕ) (h : UniqueJets p n D) :=
  (has_retraction (jetMatrix p n D) ((uniqueJets_iff_injective ..).mp h)).choose

/-- The determinant of a square combination of the jet rows. The combination
is a left inverse at the witness, so its determinant there is one. -/
def pointGuard (p : ι → Fin r → F) (n D : ℕ) : MvPolynomial (ι × Fin r) F :=
  if h : UniqueJets p n D then
    (((retraction p n D h).map C) * universalJet F ι r n D).det
  else 1

private theorem map_guard {E : Type*} [Field E] (φ : F →+* E) (x : ι → Fin r → E)
    (p : ι → Fin r → F) (n D : ℕ) (h : UniqueJets p n D) :
    eval₂Hom φ (Function.uncurry x) (pointGuard p n D) =
      (((retraction p n D h).map φ)*jetMatrix x n D).det := by
  rw [pointGuard,dif_pos h,RingHom.map_det,RingHom.mapMatrix_apply,Matrix.map_mul,eval_universalJet φ x n D]
  congr 2
  ext a b
  simp

theorem pointGuard_at_witness (p : ι → Fin r → F) (n D : ℕ) :
    eval (Function.uncurry p) (pointGuard p n D)=1 := by
  by_cases h : UniqueJets p n D
  · change eval₂Hom (RingHom.id F) _ _ = _
    rw [map_guard _ _ _ _ _ h]
    have eq := (has_retraction (jetMatrix p n D) ((uniqueJets_iff_injective ..).mp h)).choose_spec
    change retraction p n D h * jetMatrix p n D=1 at eq
    simp [eq]
  · simp [pointGuard,h]

theorem pointGuard_sufficient {E : Type*} [Field E] (φ : F →+* E) (x : ι → Fin r → E)
    (p : ι → Fin r → F) (n D : ℕ) (h : UniqueJets p n D)
    (good : eval₂Hom φ (Function.uncurry x) (pointGuard p n D)≠0) : UniqueJets x n D := by
  rw [map_guard _ _ _ _ _ h] at good
  have inj := Matrix.mulVec_injective_iff_isUnit.mpr (Matrix.isUnit_iff_isUnit_det _ |>.mpr (isUnit_iff_ne_zero.mpr good))
  apply (uniqueJets_iff_injective ..).mpr
  intro a b eq
  apply inj
  simpa only [← Matrix.mulVec_mulVec] using congrArg ((retraction p n D h).map φ).mulVec eq

/-- Proposition 3.3. All bad tuples lie in a countable union of proper
hypersurfaces, explicitly exhibited by polynomials nonvanishing at the witness. -/
theorem very_generic_points {E : Type*} [Field E] (φ : F →+* E) (p : ι → Fin r → F)
    (hp : PointsSpread p) (x : ι → Fin r → E)
    (good : ∀ n D, eval₂Hom φ (Function.uncurry x) (pointGuard p n D) ≠ 0) : PointsSpread x :=
  hp.of_jet_implication x (fun n D h ↦ pointGuard_sufficient φ x p n D h (good n D))

theorem pointsSpread_extend {E : Type*} [Field E] (φ : F →+* E) (p : ι → Fin r → F)
    (hp : PointsSpread p) : PointsSpread (fun i j ↦ φ (p i j)) := by
  apply very_generic_points φ p hp
  intro n D
  change eval₂Hom φ (φ ∘ Function.uncurry p) _ ≠ 0
  have eq:=MvPolynomial.map_eval₂Hom (RingHom.id F) (Function.uncurry p) φ (pointGuard p n D)
  change φ (eval _ _)=_ at eq
  simpa only [RingHom.comp_id,pointGuard_at_witness,map_one,ne_eq] using
    (show (eval₂Hom (φ.comp (RingHom.id F)) (fun j ↦ φ (Function.uncurry p j)) (pointGuard p n D))≠0 by
      rw [← eq,pointGuard_at_witness,map_one]; exact one_ne_zero)

end
end Spread
