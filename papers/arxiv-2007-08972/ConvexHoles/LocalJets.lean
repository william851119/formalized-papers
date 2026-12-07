import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod

namespace ConvexHoles
open PowerSeries
open scoped Classical
noncomputable section

abbrev BitField := ZMod 2
abbrev FormalBits := PowerSeries BitField

def jetIdeal (k : ℕ) : Ideal FormalBits := Ideal.span {PowerSeries.X^k}
abbrev BitsJet (k : ℕ) := FormalBits ⧸ jetIdeal k
def jet (k : ℕ) := Ideal.Quotient.mkₐ BitField (jetIdeal k)

theorem jet_eq_iff (k : ℕ) (f g : FormalBits) :
    jet k f=jet k g ↔ ∀ i : Fin k, f.coeff i = g.coeff i := by
  change Ideal.Quotient.mk _ f=Ideal.Quotient.mk _ g ↔ _
  rw [Ideal.Quotient.eq,jetIdeal,Ideal.mem_span_singleton,PowerSeries.X_pow_dvd_iff]
  simp only [map_sub,sub_eq_zero]
  exact ⟨fun h i => h i.val i.isLt,fun h i hi => h ⟨i,hi⟩⟩

/-- The full coordinate array of a truncated formal power series. -/
def jetCoefficients (k : ℕ) : BitsJet k ≃ₗ[BitField] (Fin k → BitField) := by
  let put (x : Fin k → BitField) := jet k (PowerSeries.mk fun j => if h : j<k then x ⟨j,h⟩ else 0)
  let putLin : (Fin k → BitField) →ₗ[BitField] BitsJet k := {
    toFun := put
    map_add' := by intro u v; unfold put; rw [←map_add,jet_eq_iff]; intro i; simp [i.isLt]
    map_smul' := by intro c u; unfold put; change _ = c • _
                    rw [←map_smul,jet_eq_iff]; intro i; simp [i.isLt] }
  apply LinearEquiv.symm (LinearEquiv.ofBijective putLin ?_)
  constructor
  · intro u v eq
    change put u=put v at eq
    have h := (jet_eq_iff k _ _).mp eq
    funext i
    simpa [i.isLt] using h i
  · intro y
    obtain ⟨f,rfl⟩ := Ideal.Quotient.mk_surjective y
    refine ⟨fun i => f.coeff i,?_⟩
    apply (jet_eq_iff k _ _).mpr
    intro i
    simp [i.isLt]

theorem jetCoefficients_apply (k : ℕ) (f : FormalBits) (i : Fin k) :
    jetCoefficients k (jet k f) i=f.coeff i := by
  have proof : (jetCoefficients k).symm (fun j : Fin k => f.coeff j)=jet k f := by
    apply (jet_eq_iff k _ _).mpr
    intro j
    simp [j.isLt]
  exact congrFun (((jetCoefficients k).symm_apply_eq.mp proof).symm) i

instance (k : ℕ) : FiniteDimensional BitField (BitsJet k) := Module.Finite.equiv (jetCoefficients k).symm

@[simp] theorem jet_finrank (k : ℕ) : Module.finrank BitField (BitsJet k)=k :=
  (jetCoefficients k).finrank_eq.trans (Module.finrank_fin_fun _)

abbrev JetProduct {s : ℕ} (k : Fin s → ℕ) := ∀ i, BitsJet (k i)

@[simp] theorem jetProduct_finrank {s : ℕ} (k : Fin s → ℕ) :
    Module.finrank BitField (JetProduct k) = ∑ i, k i := by
  rw [Module.finrank_pi_fintype]
  simp

end
end ConvexHoles
