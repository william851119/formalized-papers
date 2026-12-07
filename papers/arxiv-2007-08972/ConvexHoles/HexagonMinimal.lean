import ConvexHoles.HexagonLayers

namespace ConvexHoles.Hexagon
open Finset
open scoped Classical
noncomputable section

/-- Any convex polygon in a minimum shell that uses a new interior
vertex has strictly fewer vertices than the shell. This formulation
also permits the trial polygon to share vertices with the shell. -/
theorem strict_replacement {V Y B : Finset Pt} (_yv : Y⊆V) (cv : ConvexPosition Y)
    (yn : Y.Nonempty)
    (minimal : ∀Z⊆V,Z.card=Y.card → ConvexPosition Z → (Valtr.extra V Y).card≤(Valtr.extra V Z).card)
    (bv : B⊆V) (inside : (B:Set Pt)⊆convexHull ℝ (Y:Set Pt))
    (new : ∃ b∈B,b∉Y) (trial : ConvexPosition B) : B.card<Y.card := by
  by_contra! room
  obtain ⟨b,bb,by_⟩ := new
  obtain ⟨Z,bz,zb,size⟩ := exists_subsuperset_card_eq (by simpa using bb : {b}⊆B)
    (by simpa using card_pos.mpr yn : ({b}:Finset Pt).card≤Y.card) room
  have member := bz (mem_singleton_self b)
  have smaller := Valtr.fewer_extra cv (B:=Z) (show (Z:Set Pt)⊆convexHull ℝ (Y:Set Pt) from
    fun z h => inside (zb h)) member (Valtr.extra_mem.mpr ⟨bv bb,inside bb,by_⟩)
  apply smaller.not_ge (minimal Z (zb.trans bv) size ?_)
  intro z hz
  exact inter_extremePoints_subset_extremePoints_of_subset (convexHull_mono (Finset.coe_subset.mpr zb))
    ⟨subset_convexHull ℝ _ hz,trial z (zb hz)⟩

/-- In particular every nonempty convex collection of inner points is
strictly smaller than a minimum outer layer. -/
theorem inner_layer_smaller {V U B : Finset Pt} (island : IsIsland V U) (outer : (layer U).Nonempty)
    (minimal : ∀Z⊆V,Z.card=(layer U).card → ConvexPosition Z →
      (Valtr.extra V (layer U)).card≤(Valtr.extra V Z).card)
    (sub : B⊆core U) (non : B.Nonempty) (conv : ConvexPosition B) : B.card<(layer U).card := by
  have bu : B⊆U := sub.trans sdiff_subset
  obtain ⟨b,bb⟩ := non
  apply strict_replacement ((filter_subset ..).trans island.1) (layer_convex U) outer minimal
    (bu.trans island.1) _ ⟨b,bb,(mem_sdiff.mp (sub bb)).2⟩ conv
  change (B:Set Pt) ⊆ convexHull ℝ (layer U:Set Pt)
  rw [layer_hull]
  exact fun x hx => subset_convexHull ℝ _ (bu hx)

end
end ConvexHoles.Hexagon
