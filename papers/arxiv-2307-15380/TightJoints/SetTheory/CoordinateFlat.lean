import TightJoints.SetTheory.CoordinateTangent
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic

namespace TightJoints.SetTheory.Coordinate
open Curves Varieties Module Function
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] {k d : ℕ} (S : AffineSubspace K (Point d K))
    (ne : (S:Set (Point d K)).Nonempty) (dim : finrank K S.direction=k)

def frame : Basis (Fin k) K S.direction := Module.finBasisOfFinrankEq K _ dim
def embedding : Point k K →ₗ[K] Point d K := S.direction.subtype.comp (frame S dim).equivFun.symm.toLinearMap

theorem embedding_inj : Injective (embedding S dim) :=
  Subtype.val_injective.comp (frame S dim).equivFun.symm.injective

theorem embedding_range : LinearMap.range (embedding S dim)=S.direction := by
  ext v
  constructor
  · rintro ⟨x,rfl⟩; exact ((frame S dim).equivFun.symm x).property
  · intro h
    refine ⟨(frame S dim).equivFun ⟨v,h⟩,?_⟩
    simp [embedding]

def parameters : Parameters K k d where
  param := {
    toFun := fun q => embedding S dim q+ne.choose
    linear := embedding S dim
    map_vadd' := fun _ _ => by simp only [vadd_eq_add,map_add,add_assoc] }
  retract := {
    toFun := fun p => (embedding S dim).leftInverse (p-ne.choose)
    linear := (embedding S dim).leftInverse
    map_vadd' := fun p v => by simp only [vadd_eq_add,add_sub_assoc,map_add] }
  left := fun q => by
    change (embedding S dim).leftInverse ((embedding S dim q+ne.choose)-ne.choose)=q
    rw [add_sub_cancel_right,LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr (embedding_inj S dim))]

theorem param_range : Set.range (parameters S ne dim).param = (S:Set _) := by
  ext p
  constructor
  · rintro ⟨q,rfl⟩
    exact AffineSubspace.vadd_mem_of_mem_direction ((frame S dim).equivFun.symm q).property ne.choose_spec
  · intro h
    have hv : p-ne.choose∈LinearMap.range (embedding S dim) :=
      embedding_range S dim ▸ AffineSubspace.vsub_mem_direction h ne.choose_spec
    obtain ⟨q,eq⟩ := hv
    exact ⟨q,by change embedding S dim q+ne.choose=p; rw [eq,sub_add_cancel]⟩

/-- A nonempty affine k-flat as a degree-one irreducible affine variety. -/
def flatVariety : Variety K d := (parameters S ne dim).variety

@[simp] theorem flatVariety_degree : (flatVariety S ne dim).degree=1 := rfl
@[simp] theorem flatVariety_dim : (flatVariety S ne dim).dim=k := rfl

theorem flatVariety_on (p : Point d K) : (flatVariety S ne dim).On p ↔ p∈S := by
  change (parameters S ne dim).variety.On p ↔ _
  rw [Parameters.on_iff,param_range]
  rfl

theorem flatVariety_smooth (p : Point d K) (h : (flatVariety S ne dim).On p) :
    (flatVariety S ne dim).SmoothAt p h := (parameters S ne dim).smooth p h

theorem flatVariety_tangent (p : Point d K) (h : (flatVariety S ne dim).On p) :
    (flatVariety S ne dim).tangent p=S.direction :=
  ((parameters S ne dim).tangent_eq p h).trans (embedding_range S dim)

end
end TightJoints.SetTheory.Coordinate
