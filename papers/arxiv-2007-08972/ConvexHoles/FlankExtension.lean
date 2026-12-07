import ConvexHoles.PolygonSector
import ConvexHoles.SignatureWedges

namespace ConvexHoles
open Finset Set
open scoped Classical
noncomputable section

/-- A convex region with just the four selected left vertices protects their
extension by a right vertex. Any blocker that replaces the fifth vertex
by the empty-extension lemma is again a right vertex. -/
theorem four_left_extension {A B Q : Finset (Space 2)} (gp : GeneralPosition (A∪B))
    (sep : ∀a∈A,∀b∈B,a 0<b 0) (qa : Q⊆A) (four : Q.card=4)
    {W : Set (Space 2)} (cv : Convex ℝ W) (qw : (Q:Set _)⊆W)
    (clean : ∀a∈A,a∈W → a∈Q) {b : Space 2} (bb : b∈B) (bw : b∈W)
    (pos : ConvexPosition (insert b Q)) : (dividedHoles A B).Nonempty := by
  let L := (EuclideanSpace.proj (𝕜:=ℝ) (ι:=Fin 2) 0).toLinearMap
  have qcv : ConvexPosition Q := fun a aq => inter_extremePoints_subset_extremePoints_of_subset
    (convexHull_mono (𝕜:=ℝ) (Finset.coe_subset.mpr (subset_insert b Q)))
    ⟨subset_convexHull ℝ _ aq,pos a (mem_insert_of_mem aq)⟩
  have bound := convexHull_min qw cv
  have miss (x) (xb : x∈B) : x∉convexHull ℝ (Q:Set _) := by
    have h : convexHull ℝ (Q:Set _)⊆L ⁻¹' Iio (L x) :=
      convexHull_min (fun z hz=>sep z (qa hz) x xb) ((convex_Iio _).linear_preimage L)
    exact fun mem=>(lt_irrefl (L x)) (h mem)
  have hole : IsHole (A∪B) Q := by
    refine ⟨qa.trans subset_union_left,qcv,Set.disjoint_left.mpr ?_⟩
    intro x xv hi
    rcases mem_union.mp xv with xa|xb
    · exact extreme_outside_interior (qcv x (clean x xa (bound (interior_subset hi)))) hi
    · exact miss x xb (interior_subset hi)
  have bq : b∉Q := fun h=>(sep b (qa h) b bb).false
  obtain ⟨y,yv,yq,newHole,yh⟩ := extend_hole gp hole (mem_union_right A bb) bq pos
  have inside : ((insert b Q : Finset _):Set (Space 2))⊆W := by
    intro x hx
    exact (mem_insert.mp hx).elim (fun e=>e ▸ bw) (fun q=>qw q)
  have yb : y∈B := (mem_union.mp yv).resolve_left (fun ya=>yq (clean _ ya (convexHull_min inside cv yh)))
  obtain ⟨a,aq⟩ := card_pos.mp (show 0<Q.card by omega)
  exact ⟨insert y Q,mem_filter.mpr ⟨mem_holes.mpr ⟨by rw [card_insert_of_notMem yq,four],newHole⟩,
    ⟨a,mem_inter.mpr ⟨mem_insert_of_mem aq,qa aq⟩⟩,⟨y,mem_inter.mpr ⟨mem_insert_self ..,yb⟩⟩⟩⟩

/-- Every right vertex in a primitive wedge is on the far side of its
boundary chord. A point on the near side would lie in the left triangle. -/
theorem wedge_beyond_chord {c u v p : Space 2} (ori : 0<planarOrientation c u v)
    (w : p∈planarWedge c u v) (hc : c 0<p 0) (hu : u 0<p 0) (hv : v 0<p 0) :
    0<planarOrientation u p v := by
  obtain ⟨a,b⟩ := (mem_wedge_iff_sides ori).mp w
  by_contra! neg
  have e : 0≤planarOrientation u v p := by rw [orientation_swap u p v]; linarith
  have f : 0≤planarOrientation v c p := by rwa [orientation_cyclic v c p]
  have tri := (mem_triangle_iff_sides ori).mpr ⟨a,e,f⟩
  let L := (EuclideanSpace.proj (𝕜:=ℝ) (ι:=Fin 2) 0).toLinearMap
  have sub : convexHull ℝ ({c,u,v} : Set (Space 2))⊆L ⁻¹' Iio (L p) := by
    apply convexHull_min _ ((convex_Iio _).linear_preimage L)
    intro x hx
    change x 0<p 0
    rcases hx with rfl|rfl|rfl <;> assumption
  exact lt_irrefl (p 0) (sub tri)

end
end ConvexHoles
