import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Abel

namespace TightJoints.Structural.Generic
open Finset Function Module
open scoped Classical
noncomputable section

abbrev Space (K : Type*) (d : ℕ) := Fin d→K
abbrev Layer (M d : ℕ) := ↥((univ : Finset (Fin M)).powersetCard d)

/-- A family of affine equations in the general position stipulated in
Example 1.1. Each d-fold intersection consists of one point, and different
d-subsets have different intersection points. -/
structure Family (K : Type*) [Field K] (d M : ℕ) where
  normal : Fin M→Space K d →ₗ[K] K
  level : Fin M→K
  vertex : Layer M d→Space K d
  intersection : ∀D : Layer M d, ∀p : Space K d,
    (∀i∈D.val, normal i p=level i) ↔ p=vertex D
  distinct : Injective vertex

namespace Family
variable {K : Type*} [Field K] {d M : ℕ} (H : Family K d M)

def flat (E : Finset (Fin M)) : Set (Space K d) := {p | ∀i∈E, H.normal i p=H.level i}
def line (p v : Space K d) := Set.range (fun t : K=>p+t • v)

theorem vertex_on (D : Layer M d) {j : Fin M} (hj : j∈D.val) :
    H.normal j (H.vertex D)=H.level j := (H.intersection D _).mpr rfl j hj

def label (D : Layer M d) : Fin d ≃ ↥D.val :=
  (Fintype.equivFinOfCardEq ((Fintype.card_coe _).trans (mem_powersetCard.mp D.property).2)).symm

def normals (D : Layer M d) : Space K d →ₗ[K] Space K d :=
  LinearMap.pi (fun i=>H.normal (label D i).val)

theorem normals_injective (D : Layer M d) : Injective (H.normals D) := by
  apply LinearMap.ker_eq_bot.mp
  apply le_antisymm _ bot_le
  intro v hv
  have vanish : H.normals D v=0 := hv
  have same : H.vertex D+v=H.vertex D := (H.intersection D _).mp (by
    intro i hi
    obtain ⟨j,id⟩:=(label D).surjective ⟨i,hi⟩
    have zero := congrFun vanish j
    change H.normal (label D j).val v=0 at zero
    rw [id] at zero
    rw [map_add,H.vertex_on D hi,zero,add_zero])
  exact (add_eq_left.mp same : v=0)

def coord (D : Layer M d) : Space K d ≃ₗ[K] Space K d :=
  LinearEquiv.ofBijective (H.normals D) ⟨H.normals_injective D,
    LinearMap.injective_iff_surjective.mp (H.normals_injective D)⟩

def axes (D : Layer M d) : Basis (Fin d) K (Space K d) :=
  (Pi.basisFun K (Fin d)).map (H.coord D).symm

theorem axis_normal (D : Layer M d) (i j : Fin d) :
    H.normal (label D j).val (H.axes D i)=if j=i then 1 else 0 := by
  rw [axes,Basis.map_apply]
  calc
    _ = (Pi.basisFun K (Fin d) i) j :=
      congrFun ((H.coord D).apply_symm_apply (Pi.basisFun K (Fin d) i)) j
    _ = _ := by simp [Pi.basisFun_apply,Pi.single_apply,eq_comm]

theorem facet_line (D : Layer M d) (i : Fin d) :
    H.flat (D.val.erase (label D i).val)=line (H.vertex D) (H.axes D i) := by
  ext p
  constructor
  · intro hp
    let v := p-H.vertex D
    let t := H.normal (label D i).val v
    have eq : v=t • H.axes D i := by
      apply H.normals_injective D
      funext j
      change H.normal (label D j).val v=H.normal (label D j).val (t • H.axes D i)
      rw [map_smul,H.axis_normal]
      by_cases ne : j=i
      · subst j; simp [t]
      · have diff : (label D j).val ≠ (label D i).val :=
          fun e=>ne ((label D).injective (Subtype.ext e))
        have loc := hp _ (mem_erase.mpr ⟨diff,(label D j).property⟩)
        simp [ne,v,map_sub,loc,H.vertex_on D (label D j).property]
    exact ⟨t,by change H.vertex D+t • H.axes D i=p; rw [←eq]; dsimp [v]; abel⟩
  · rintro ⟨t,rfl⟩ j hj
    obtain ⟨ne,inside⟩:=mem_erase.mp hj
    obtain ⟨u,eu⟩:=(label D).surjective ⟨j,inside⟩
    have diff : u≠i := fun e=>ne ((congrArg Subtype.val eu).symm.trans (congrArg (fun w=>(label D w).val) e))
    have zero := H.axis_normal D i u
    rw [eu,if_neg diff] at zero
    simp [map_add,map_smul,zero,H.vertex_on D inside]

end Family
end
end TightJoints.Structural.Generic
