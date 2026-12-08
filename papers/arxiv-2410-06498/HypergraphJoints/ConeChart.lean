import HypergraphJoints.AxisGeometry
import TightJoints.SetTheory.Hyperplanes
import TightJoints.SetTheory.Transverse

namespace HypergraphJoints.Cone
open Finset Module TightJoints.SetTheory.Projected
open scoped Classical
noncomputable section
variable {V K : Type*} [DecidableEq V] [Field K] {d : ℕ} {e : V ↪ K}

/-- The tangent directions obtained by deleting the original d vertices
from a cone copy give a basis after projection. -/
def frame (N : Nodes e d) (D : Finset V) (u : Fin d ↪ V) (inside : ∀j,u j∈D) :
    Basis (Fin d) K (Space K d) := by
  let I := univ.map u
  let v : Fin d ≃ I := Equiv.ofBijective (fun i=>⟨u i,mem_map_of_mem _ (mem_univ _)⟩)
    ⟨fun _ _ eq=>u.injective (congrArg Subtype.val eq),fun z=>by
       obtain ⟨i,_,h⟩:=mem_map.mp z.property
       exact ⟨i,Subtype.ext h⟩⟩
  have sub : I⊆D := by intro x hx; obtain ⟨i,_,rfl⟩:=mem_map.mp hx; exact inside i
  exact basisOfPiSpaceOfLinearIndependent (projected_independent N D I sub v)

theorem frame_apply (N : Nodes e d) (D : Finset V) (u : Fin d ↪ V) (inside) (j : Fin d) :
    frame N D u inside j = (fun i=>(vertex e (D.erase (u j))).eval (N.node i)) := by
  unfold frame
  rw [coe_basisOfPiSpaceOfLinearIndependent]
  rfl

def point (N : Nodes e d) (D : Finset V) : Space K d := fun j => (vertex e D).eval (N.node j)

omit [DecidableEq V] in
theorem point_injective (N : Nodes e d) (hd : 0<d) : Function.Injective (point N) :=
  fun _ _ h => N.separates ⟨0,hd⟩ (congrFun h ⟨0,hd⟩)

def chart (N : Nodes e d) (D : Finset V) (u : Fin d ↪ V) (inside : ∀j,u j∈D) : Space K d≃ᵃ[K]Space K d :=
  (frame N D u inside).equivFun.symm.toAffineEquiv.trans (AffineEquiv.constVAdd K _ (point N D))

@[simp] theorem chart_zero (N : Nodes e d) (D : Finset V) (u : Fin d ↪ V) (inside) :
    chart N D u inside 0=point N D := by simp [chart]

/-- Every cone edge is sent to the right flat by the same affine chart. -/
theorem chart_flat (N : Nodes e d) (hd : 0<d) (D : Finset V) (u : Fin d ↪ V) (inside)
    (s : Finset (Fin d)) (E : Finset V) (sub : E⊆D) (missing : ∀j,j∉s → u j∉E)
    (size : D.card-E.card=d-s.card) :
    vertexFlat (r:=D.card) N E = (coordinateFlat K s).map (chart N D u inside).toAffineMap := by
  let B := frame N D u inside
  let F := vertexFlat (r:=D.card) N E
  let A := chart N D u inside
  have sends : (coordinateFlat K s).map A.toAffineMap≤F := by
    rintro _ ⟨x,hx,rfl⟩
    have sum : (∑j,x j • B j)∈F.direction := by
      apply Submodule.sum_mem
      intro j _
      by_cases h : j∈s
      · rw [show x j=0 from hx j h,zero_smul]; exact F.direction.zero_mem
      · apply F.direction.smul_mem
        rw [show B j=(fun i=>(vertex e (D.erase (u j))).eval (N.node i)) from frame_apply ..]
        exact deletion_mem_direction N rfl sub (mem_sdiff.mpr ⟨inside _,missing j h⟩)
    have belongs := AffineSubspace.vadd_mem_of_mem_direction sum (point_mem_flat N rfl sub)
    change point N D + B.equivFun.symm x∈F
    rw [Basis.equivFun_symm_apply,add_comm]
    exact belongs
  have dim : finrank K F.direction=d-s.card := (flat_dimension N E hd (by omega)).trans size
  have dir : ((coordinateFlat K s).map A.toAffineMap).direction=F.direction := by
    apply Submodule.eq_of_le_of_finrank_eq (AffineSubspace.direction_le sends)
    rw [dim,AffineSubspace.map_direction,Submodule.toAffineSubspace_direction]
    exact (LinearEquiv.finrank_map_eq A.linear (coordinateSpace K s)).trans (coordinate_finrank s)
  apply AffineSubspace.ext_of_direction_eq dir.symm
  exact ⟨point N D,point_mem_flat N rfl sub,⟨0,(coordinateSpace K s).zero_mem,chart_zero ..⟩⟩

end
end HypergraphJoints.Cone
