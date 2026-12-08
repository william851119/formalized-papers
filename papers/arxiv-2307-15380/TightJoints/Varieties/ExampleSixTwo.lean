import TightJoints.Varieties.SixPlanes

namespace TightJoints.Varieties.SixPlanes
open Curves SetTheory SetTheory.Coordinate Finset Module Multiplicity
open scoped Classical
noncomputable section
variable {V K : Type*} [Fintype V] [Field K]

/-- The four-wise intersections of the hyperplane arrangement. -/
def intersection (H : V→AffineSubspace K (Point 6 K)) (l : Faces V) :=
  ⨅ v : ↥l.val,H v.val

theorem mem_intersection (H : V→AffineSubspace K (Point 6 K)) (l : Faces V) (x : Point 6 K) :
    x∈intersection H l ↔ ∀ v∈l.val,x∈H v := by
  change x∈⨅ v : ↥l.val,H v.val ↔ _
  simp [AffineSubspace.mem_iInf_iff]

variable (H : V→AffineSubspace K (Point 6 K))
    (nonempty : ∀ l,(intersection H l : Set (Point 6 K)).Nonempty)
    (dimension : ∀ l,finrank K (intersection H l).direction=2)

def plane (l : Faces V) := flatVariety (intersection H l) (nonempty l) (dimension l)

/-- Example 6.2 in a hyperplane arrangement in general position. The
six hyperplanes through p have independent normal coordinates, expressed
by a basis b dual to their normals. All four-wise intersections are
nonempty two-flats. Labels include the hyperplanes missing p as well. -/
theorem example6_2 (u : Fin 6 ↪ V) (p : Point 6 K)
    (through : ∀v,p∈H v ↔ v∈univ.map u) (b : Basis (Fin 6) K (Point 6 K))
    (dual : ∀ j i,j≠i → b j∈(H (u i)).direction) :
    packingNumber (edgesAt (plane H nonempty dimension) (fun _=> (0 : Fin 1)) (fun _=>3) p)=5 := by
  have incident (l : Faces V) : (plane H nonempty dimension l).On p ↔ l.val⊆univ.map u := by
    rw [plane,flatVariety_on,mem_intersection]
    exact forall₂_congr (fun v _ => through v)
  apply packing_five u p (plane H nonempty dimension) (fun _=>rfl) b incident
    (fun _ h=>flatVariety_smooth _ _ _ _ h)
  intro l sub j outside
  have on := (incident l).mpr sub
  rw [plane,flatVariety_tangent _ _ _ _ on]
  have base := (flatVariety_on ..).mp on
  have plus : b j+ p ∈ intersection H l := by
    apply (mem_intersection ..).mpr
    intro v hv
    obtain ⟨i,_,rfl⟩ := mem_map.mp (sub hv)
    exact AffineSubspace.vadd_mem_of_mem_direction (dual j i (fun eq=>outside (eq ▸ hv)))
      ((mem_intersection ..).mp base _ hv)
  simpa only [vsub_eq_sub,add_sub_cancel_right] using AffineSubspace.vsub_mem_direction plus base

end
end TightJoints.Varieties.SixPlanes
