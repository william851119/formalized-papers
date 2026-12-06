import Spread.PointLocus

namespace Spread
open MvPolynomial Matrix
open scoped Classical
noncomputable section
variable {F : Type*} [Field F] {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

/-- Full column rank is detected by the determinants of the square row minors. -/
theorem injective_iff_minor (A : Matrix m n F) :
    Function.Injective A.mulVec ↔ ∃ rows : n → m,(A.submatrix rows id).det≠0 := by
  classical
  constructor
  · intro hin
    obtain ⟨B,left⟩:=has_retraction A hin
    by_contra! vanish
    let f := (Matrix.detRowAlternating (n:=n) (R:=F)).toMultilinearMap
    have eq : B*A = fun i ↦ ∑ j,B i j • A j := by
      ext i k
      simp [Matrix.mul_apply,Finset.sum_apply,Pi.smul_apply]
    have zero : (B*A).det=0 := by
      change f (B*A)=0
      rw [eq,f.map_sum]
      apply Finset.sum_eq_zero
      intro s _
      rw [f.map_smul_univ]
      change _ • (A.submatrix s id).det=0
      rw [vanish,smul_zero]
    simp [left] at zero
  · rintro ⟨s,hs⟩ a b eq
    have hin:=Matrix.mulVec_injective_iff_isUnit.mpr (Matrix.isUnit_iff_isUnit_det _ |>.mpr (isUnit_iff_ne_zero.mpr hs))
    apply hin
    funext i
    exact congrFun eq (s i)

/-- The full-jet-rank locus is exactly the union of principal open sets
where one of the polynomial minors of the universal jet matrix is nonzero. -/
theorem fullRank_open_cover {E ι : Type*} [Field E] [Fintype ι] {r : ℕ}
    (φ : F →+* E) (p : ι → Fin r → E) (k D : ℕ) :
    UniqueJets p k D ↔ ∃ rows : Indices r D → ι × Indices r k,
      eval₂Hom φ (Function.uncurry p) (((universalJet F ι r k D).submatrix rows id).det)≠0 := by
  rw [uniqueJets_iff_injective,injective_iff_minor]
  apply exists_congr
  intro rows
  rw [RingHom.map_det]
  have eq : (eval₂Hom φ (Function.uncurry p)).mapMatrix ((universalJet F ι r k D).submatrix rows id) =
      (jetMatrix p k D).submatrix rows id := by
    rw [← eval_universalJet φ p k D]
    rfl
  rw [eq]

end
end Spread
