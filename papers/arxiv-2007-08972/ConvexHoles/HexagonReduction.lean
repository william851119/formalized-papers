import ConvexHoles.HexagonEndgame
import ConvexHoles.ValtrBound
import ConvexHoles.HoleCountEstimates

namespace ConvexHoles.Hexagon
open Finset
open scoped Classical
noncomputable section

/-- Local multiple-sector estimate required of sufficiently large
minimal shells. Every list in this statement is a cyclic enumeration of
the actual geometric layer, and all of its sector points come from the
canonical empty triangles. -/
def MinimalRunEstimate : Prop := ∀ {V W : Finset Pt},GeneralPosition V → IsIsland V W →
    (layer W).card=181 → (∀Z⊆V,Z.card=(layer W).card → ConvexPosition Z →
      (Valtr.extra V (layer W)).card≤(Valtr.extra V Z).card) →
    (∀H : Finset Pt,H.card=6 → ¬IsHole V H) →
    ∀{b c : ℕ} [NeZero b] [NeZero c] {B : Fin b ↪ Pt} {C : Fin c ↪ Pt} {d : Pt},
      LayeredFan V (core W) B C d → RunBound V (layer W) (core W) B d

/-- The complete reduction from a large arbitrary general-position
configuration to its true minimum-shell sector estimate. -/
theorem six_hole_from_sector_bound (estimate : MinimalRunEstimate) : GuaranteedHole 2 6 := by
  obtain ⟨N,start⟩ := deep_minimal_shell
  refine ⟨N,fun V size gp => ?_⟩
  by_contra! noHex
  obtain ⟨W,island,order,deep,minimal⟩ := start V size gp noHex
  have minW : ∀Z⊆V,Z.card=(layer W).card → ConvexPosition Z →
      (Valtr.extra V (layer W)).card≤(Valtr.extra V Z).card :=
    fun Z zv size cv => minimal Z zv (size.trans order) cv
  let U := core W
  have uv : U⊆V := sdiff_subset.trans island.1
  have cv : core U⊆V := sdiff_subset.trans uv
  obtain ⟨d,dc⟩ := deep
  have bs := layer_card_of_core gp uv ⟨d,(mem_sdiff.mp dc).1⟩
  have cs := layer_card_of_core gp cv ⟨d,dc⟩
  letI : NeZero (layer U).card := ⟨by omega⟩
  letI : NeZero (layer (core U)).card := ⟨by omega⟩
  obtain ⟨B,bi,bt⟩ := cyclic_enumeration (B:=layer U) gp ((filter_subset ..).trans uv) (layer_convex U) (card_pos.mp (by omega))
  obtain ⟨C,ci,ct⟩ := cyclic_enumeration (B:=layer (core U)) gp ((filter_subset ..).trans cv) (layer_convex (core U)) (card_pos.mp (by omega))
  have h (x) (xc : x∈core (core U)) : LayeredFan V U B C x :=
    ⟨gp,core_island island,bs,by omega,bi,ci,bt,ct,xc⟩
  exact impossible_shell gp island order minW noHex (h d dc) (fun x xc =>
    estimate gp island order minW noHex (h x xc))

/-- The planar prerequisite of the paper's count for d+4 vertices, with
the remaining minimal-shell estimate explicit. -/
theorem counts_from_sector_bound (estimate : MinimalRunEstimate) {d : ℕ} (hd : 2≤d) :
    HoleCountLower d (d+4) (d-1) 0 :=
  d_plus_four_from_hexagons hd (Valtr.le_guaranteedSize (by decide) (six_hole_from_sector_bound estimate))

/-- For an actual hull island, its remaining points are precisely the
additional ambient points enclosed by its boundary layer. -/
theorem core_eq_extra_of_island {V W : Finset Pt} (island : IsIsland V W) :
    core W=Valtr.extra V (layer W) := by
  ext x
  rw [Valtr.extra_mem,layer_hull]
  constructor
  · intro h
    obtain ⟨xw,inner⟩ := mem_sdiff.mp h
    exact ⟨island.1 xw,subset_convexHull ℝ _ xw,inner⟩
  · rintro ⟨xv,inside,inner⟩
    exact mem_sdiff.mpr ⟨island.2 x xv inside,inner⟩

end
end ConvexHoles.Hexagon
