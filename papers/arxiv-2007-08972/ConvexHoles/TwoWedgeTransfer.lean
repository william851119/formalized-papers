import ConvexHoles.SplitWedge
import ConvexHoles.TerminalTripleSupport
import ConvexHoles.UpperWedgeWindow
import ConvexHoles.AdjacentIndexSectors

namespace ConvexHoles
open Finset
open scoped Classical
noncomputable section

theorem reflex_two_wedges {c u m v : Space 2} (upper : 0<planarOrientation c m u)
    (lower : 0<planarOrientation c v m) (reflex : 0<planarOrientation c u v) :
    reflexWedge c u v=planarWedge c m u∪planarWedge c v m := by
  ext x
  rw [mem_reflex_iff_sides reflex,Set.mem_union,mem_wedge_iff_sides upper,mem_wedge_iff_sides lower,
    orientation_swap c x u,orientation_swap c v x,orientation_swap c m x]
  have det : planarOrientation c u v*planarOrientation c m x + planarOrientation c m u*planarOrientation c v x =
      planarOrientation c x u*planarOrientation c v m := by unfold planarOrientation; ring
  constructor
  · intro either
    rcases le_total 0 (planarOrientation c m x) with side|side
    · left
      refine ⟨side,?_⟩
      rcases either with h|h
      · linarith
      · by_contra! bad
        have l := mul_nonneg reflex.le side
        have r := mul_nonneg upper.le (show 0≤planarOrientation c v x by linarith)
        linarith [mul_neg_of_neg_of_pos bad lower]
    · right
      refine ⟨?_,by linarith⟩
      rcases either with h|h
      · by_contra! bad
        have l := mul_nonpos_of_nonneg_of_nonpos reflex.le side
        have r := mul_neg_of_pos_of_neg upper bad
        linarith [mul_nonneg (show 0≤planarOrientation c x u by linarith) lower.le]
      · linarith
  · rintro (⟨_,hx⟩|⟨hx,_⟩)
    exacts [.inl (by linarith),.inr (by linarith)]

/-- Emptiness transfers across two consecutive sectors if a quadrilateral
using the outer boundary also uses a non-apex point of that sector. -/
theorem two_wedge_hole_transfer {A B H : Finset (Space 2)} {c u m v : Space 2} {i j : ℕ}
    (gp : GeneralPosition (A∪B)) (ca : c∈A) (sep : ∀a∈A,∀b∈B,a 0<b 0)
    (clear : ∀x∈A,x≠c → x 0≠c 0) (forwardM : c 0<m 0) (forwardV : c 0<v 0)
    (hi : IndexedPrimitive A B c i m u) (lo : IndexedPrimitive A B c j v m) (uv : u≠v)
    (localHole : IsHole ((A∪B).filter (·∈planarWedge c m u∪planarWedge c v m)) H)
    (marked : u∈H → ∃t∈H,t≠u ∧ t≠c ∧ t∈planarWedge c m u) : IsHole (A∪B) H := by
  have cu : c≠u := by rintro rfl; have := hi.positive; simpa using this
  have cv : c≠v := fun eq=>forwardV.ne (congrArg (fun x : Space 2=>x 0) eq)
  let W := planarWedge c m u∪planarWedge c v m
  have support (D : Set (Space 2)) (conv : Convex ℝ D) (sub : D⊆W) (hs : (H:Set _)⊆D) : IsHole (A∪B) H := by
    refine ⟨localHole.1.trans (filter_subset ..),localHole.2.1,Set.disjoint_left.mpr ?_⟩
    intro x xm xi
    exact Set.disjoint_left.mp localHole.2.2 (mem_filter.mpr ⟨xm,sub (convexHull_min hs conv (interior_subset xi))⟩) xi
  have gA := generalPosition_subset gp (Finset.subset_union_left (s₁:=A) (s₂:=B))
  have nz := orientation_nonzero gA ca hi.last lo.first cu cv uv
  rcases lt_or_gt_of_ne nz with convexCase|reflex
  · have pos : 0<planarOrientation c v u := by rw [orientation_swap]; linarith
    have eq : W=planarWedge c v u := by rw [wedge_split lo.positive hi.positive pos]; exact Set.union_comm ..
    apply support W (eq ▸ convex_planarWedge ..) (fun _ h=>h)
    exact fun _ xh=>(mem_filter.mp (localHole.1 xh)).2
  · have eq := reflex_two_wedges hi.positive lo.positive reflex
    have ul : u 0<c 0 := by
      by_contra! le
      have ur := le.lt_of_ne (clear u hi.last cu.symm).symm
      have orient := (orientation_pos_iff_slope_lt forwardV ur).mpr
        (((orientation_pos_iff_slope_lt forwardV forwardM).mp lo.positive).trans
        ((orientation_pos_iff_slope_lt forwardM ur).mp hi.positive))
      rw [orientation_swap] at orient
      linarith
    obtain ⟨K⟩ := reflex_coordinates gA ca hi.last lo.first cu cv uv
    let L := (EuclideanSpace.proj (𝕜:=ℝ) (ι:=Fin 2) 0).toLinearMap.toAffineMap
    have side := mixed_reflex_halfplane K ca L sep ul forwardV (by
      intro x xa xw xc xu xv
      rcases (eq ▸ xw) with left|right
      · rcases hi.clean x xa left with h|h|h
        exacts [(xc h).elim,h ▸ forwardM,(xu h).elim]
      · rcases lo.clean x xa right with h|h|h
        exacts [(xc h).elim,(xv h).elim,h ▸ forwardM])
    by_cases uh : u∈H
    · obtain ⟨t,th,tu,tc,tw⟩ := marked uh
      have sub : planarWedge c m u⊆reflexWedge c u v := eq ▸ Set.subset_union_left
      apply terminal_marked_hole gp K (mem_union_left _ ca) cu uh th tu tc
        (terminal_sector_side K sub (wedge_vertices ..).2.2 tw) side
      have filterEq : (A∪B).filter (·∈reflexWedge c u v)=(A∪B).filter (·∈planarWedge c m u∪planarWedge c v m) := by
        ext x; simp [eq]
      rwa [filterEq]
    · refine support (K.α ⁻¹' Set.Iic 0) (Convex.affine_preimage _ (convex_Iic _)) ?_ ?_
      · intro x hx
        change x∈planarWedge c m u∪planarWedge c v m
        rw [←eq]
        exact (K.wide x).mpr (.inl hx)
      · intro x xh
        obtain ⟨xv,xw⟩ := mem_filter.mp (localHole.1 xh)
        exact side x xv (eq ▸ xw) (fun h=>uh (h ▸ xh))

end
end ConvexHoles
