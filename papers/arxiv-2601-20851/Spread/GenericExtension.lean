import Spread.HyperplaneLocus
import Mathlib.RingTheory.Localization.FractionRing

namespace Spread
open MvPolynomial
open scoped Classical
noncomputable section
variable {F E : Type*} [Field F] [Field E] {ι : Type*} [Fintype ι] {r : ℕ}

theorem eval₂_mapped {σ : Type*} (φ : F →+* E) (y : σ → F) (g : MvPolynomial σ F) :
    eval₂Hom φ (φ ∘ y) g = φ (eval y g) := by
  simpa only [RingHom.comp_id] using (map_eval₂Hom (RingHom.id F) y φ g).symm

theorem linesSpread_extend (φ : F →+* E) (L : ι → Line F (r+1)) (hl : LinesSpread L) :
    LinesSpread (fun i ↦ (L i).extend φ) := by
  obtain ⟨H,ok⟩:=hl
  obtain ⟨Q,_,good⟩:=very_generic_hyperplane φ L H ok (φ ∘ H.coefficients) (fun n D ↦ by
    rw [eval₂_mapped]
    exact (map_ne_zero φ).mpr (sectionGuard_at_witness L H ok n D))
  exact ⟨Q,good⟩

abbrev GenericField (F : Type*) [Field F] (r : ℕ) := FractionRing (MvPolynomial (Coefficients r) F)

def genericEmbedding (F : Type*) [Field F] (r : ℕ) : F →+* GenericField F r :=
  (algebraMap (MvPolynomial (Coefficients r) F) (GenericField F r)).comp C

def genericCoefficients (F : Type*) [Field F] (r : ℕ) (j : Coefficients r) : GenericField F r :=
  algebraMap (MvPolynomial (Coefficients r) F) (GenericField F r) (X j)

theorem eval_generic {g : MvPolynomial (Coefficients r) F} :
    eval₂Hom (genericEmbedding F r) (genericCoefficients F r) g =
      algebraMap (MvPolynomial (Coefficients r) F) (GenericField F r) g := by
  have h : eval₂Hom (genericEmbedding F r) (genericCoefficients F r) =
      algebraMap (MvPolynomial (Coefficients r) F) (GenericField F r) := by
    apply MvPolynomial.ringHom_ext
    · intro z; simp [genericEmbedding]
    · intro j; simp [genericCoefficients]
  exact DFunLike.congr_fun h g

/-- A single extension has a spread section avoiding every point defined over
the original field. This includes any prescribed finite forbidden set. -/
theorem exists_extended_avoiding (L : ι → Line F (r+1)) (hl : LinesSpread L) :
    ∃ Q : Plane (GenericField F r) r,
      SpreadSection (fun i ↦ (L i).extend (genericEmbedding F r)) Q ∧
      ∀ y : Fin (r+1) → F, genericEmbedding F r ∘ y ∉ Q.carrier := by
  obtain ⟨H,ok⟩:=hl
  let φ:=genericEmbedding F r
  let x:=genericCoefficients F r
  have inj := IsFractionRing.injective (MvPolynomial (Coefficients r) F) (GenericField F r)
  have good (n D) : eval₂Hom φ x (sectionGuard L H ok n D) ≠ 0 := by
    rw [eval_generic]
    intro zero
    have z := inj (zero.trans (map_zero _).symm)
    exact sectionGuard_at_witness L H ok n D (by simp [z])
  obtain ⟨Q,qx,qs⟩:=very_generic_hyperplane φ L H ok x good
  refine ⟨Q,qs,?_⟩
  intro y mem
  let g : MvPolynomial (Coefficients r) F := form y-X none
  have nonzero : g≠0 := by
    intro z
    let z₁ : Coefficients r → F := fun j ↦ j.elim 1 (fun _ ↦ 0)
    have h:=congrArg (eval z₁) z
    simp [g,form,z₁] at h
  have gh : eval₂Hom φ x g=0 := by
    rw [← qx]
    change eval₂Hom φ Q.coefficients (form y-X none)=_
    rw [map_sub,eval_form,eval₂Hom_X',sub_eq_zero]
    exact mem
  rw [eval_generic] at gh
  exact nonzero (inj (gh.trans (map_zero _).symm))

end
end Spread
