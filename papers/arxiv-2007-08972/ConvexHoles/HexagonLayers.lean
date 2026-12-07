import ConvexHoles.ValtrProjection
import ConvexHoles.ValtrShell
import ConvexHoles.SlabCount

namespace ConvexHoles.Hexagon
open Finset Set
open scoped Classical
noncomputable section

abbrev Pt := Space 2

/-- Extreme vertices of the current finite planar configuration. -/
def layer (U : Finset Pt) : Finset Pt := U.filter (·∈(convexHull ℝ (U:Set _)).extremePoints ℝ)

def core (U : Finset Pt) : Finset Pt := U\layer U

/-- All original points of the hull belong to the selected configuration. -/
def IsIsland (V U : Finset Pt) := U⊆V ∧ ∀ x∈V,x∈convexHull ℝ (U:Set _) → x∈U

theorem layer_hull (U : Finset Pt) : convexHull ℝ (↑(layer U):Set Pt) = convexHull ℝ (↑U:Set Pt) := by
  have ext_eq : (↑(layer U):Set Pt)=(convexHull ℝ (U:Set Pt)).extremePoints ℝ := by
    ext x
    change x∈U.filter (·∈(convexHull ℝ (U:Set Pt)).extremePoints ℝ) ↔ _
    rw [mem_filter]
    exact ⟨And.right,fun h => ⟨extremePoints_convexHull_subset h,h⟩⟩
  have comp : IsCompact (convexHull ℝ (↑U:Set Pt)) := U.finite_toSet.isCompact_convexHull ℝ
  have eq := closure_convexHull_extremePoints comp (convex_convexHull ℝ (↑U:Set Pt))
  rw [←ext_eq,((layer U).finite_toSet.isCompact_convexHull ℝ).isClosed.closure_eq] at eq
  exact eq

theorem layer_convex (U : Finset Pt) : ConvexPosition (layer U) := by
  intro x hx
  rw [layer_hull]
  exact (mem_filter.mp hx).2

theorem core_island {V U : Finset Pt} (h : IsIsland V U) : IsIsland V (core U) := by
  have sub : core U⊆U := sdiff_subset
  refine ⟨sub.trans h.1,fun x hx inside => ?_⟩
  have hull := convexHull_mono (𝕜:=ℝ) (Finset.coe_subset.mpr sub)
  have xu := h.2 x hx (hull inside)
  by_contra outside
  have xl : x∈layer U := by
    by_contra out
    exact outside (mem_sdiff.mpr ⟨xu,out⟩)
  exact outside (extremePoints_convexHull_subset
    (inter_extremePoints_subset_extremePoints_of_subset hull ⟨inside,(mem_filter.mp xl).2⟩))

/-- Six outer vertices in a slab that avoids the inner points already form
an empty hexagon, irrespective of the depth of the remaining configuration. -/
theorem layer_size_of_no_hexagon {V U : Finset Pt} (island : IsIsland V U)
    (none : ∀ H : Finset Pt,H.card=6 → ¬IsHole V H) :
    (layer U).card≤5*((core U).card+1) := by
  classical
  obtain ⟨L,inj⟩ := separating_functional V
  let A := layer U
  let Z := core U
  let lower (y : Pt) := Z.filter (fun z => L z<L y)
  have av : A⊆V := (filter_subset ..).trans island.1
  have zv : Z⊆V := sdiff_subset.trans island.1
  have different {z y : Pt} (hz : z∈Z) (hy : y∈A) : L z≠L y :=
    fun eq => (mem_sdiff.mp hz).2 (inj (zv hz) (av hy) eq ▸ hy)
  by_contra! large
  obtain ⟨k,_,many⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (s:=A) (t:=Finset.range (Z.card+1)) (f:=fun y => (lower y).card) (n:=5)
    (fun y _ => mem_range.mpr (Nat.lt_succ_of_le (card_le_card (filter_subset ..))))
    (by simpa [A,Z,mul_comm] using large)
  obtain ⟨H,group,size⟩ := exists_subset_card_eq (by omega : 6≤(A.filter (fun y => (lower y).card=k)).card)
  have slice {y} (hy : y∈H) : y∈A ∧ (lower y).card=k := mem_filter.mp (group hy)
  have ha := group.trans (filter_subset ..)
  have hull := convexHull_mono (𝕜:=ℝ) (Finset.coe_subset.mpr ha)
  apply none H size
  refine ⟨ha.trans av,fun x hx => inter_extremePoints_subset_extremePoints_of_subset hull
    ⟨subset_convexHull ℝ _ hx,layer_convex U x (ha hx)⟩,Set.disjoint_left.mpr ?_⟩
  intro z hz inside
  have zin := interior_subset inside
  have zu := island.2 z hz (layer_hull U ▸ hull zin)
  have za : z∉A := fun h => extreme_outside_interior (layer_convex U z h) (interior_mono hull inside)
  have zz : z∈Z := mem_sdiff.mpr ⟨zu,za⟩
  by_cases low : ∃ a∈H,L a<L z
  · obtain ⟨a,ah,az⟩ := low
    have side : (H:Set Pt)⊆L ⁻¹' Set.Iio (L z) := by
      intro b bh
      change L b<L z
      apply lt_of_not_ge
      intro high
      have zb := lt_of_le_of_ne high (different zz (ha bh))
      have sub : lower a ⊆ lower b := fun x hx => mem_filter.mpr
        ⟨(mem_filter.mp hx).1,(mem_filter.mp hx).2.trans (az.trans zb)⟩
      have strict : lower a ⊂ lower b := (Finset.ssubset_iff_of_subset sub).mpr
        ⟨z,mem_filter.mpr ⟨zz,zb⟩,fun h => az.not_gt (mem_filter.mp h).2⟩
      have big := Finset.card_lt_card strict
      rw [(slice ah).2,(slice bh).2] at big
      exact big.false
    exact (lt_irrefl (L z)) (convexHull_min side ((convex_Iio _).affine_preimage L.toAffineMap) zin)
  · have side : (H:Set Pt)⊆L ⁻¹' Set.Ioi (L z) := fun b bh =>
      lt_of_le_of_ne (le_of_not_gt (fun lt => low ⟨b,bh,lt⟩)) (different zz (ha bh))
    exact (lt_irrefl (L z)) (convexHull_min side ((convex_Ioi _).affine_preimage L.toAffineMap) zin)

/-- If the first three convex layers contain every point of an island with
no empty hexagon, its outer layer has at most 180 vertices. -/
theorem three_layers_bound {V U : Finset Pt} (island : IsIsland V U)
    (none : ∀ H : Finset Pt,H.card=6 → ¬IsHole V H) (exhaust : core (core (core U))=∅) :
    (layer U).card≤180 := by
  have split (T : Finset Pt) : T.card=(layer T).card+(core T).card := by
    rw [core,card_sdiff_of_subset (show layer T⊆T from filter_subset ..)]
    have := Finset.card_le_card (show layer T⊆T from filter_subset ..)
    omega
  have a := layer_size_of_no_hexagon island none
  have b := layer_size_of_no_hexagon (core_island island) none
  have c := layer_size_of_no_hexagon (core_island (core_island island)) none
  rw [exhaust,Finset.card_empty] at c
  have s := split (core (core U))
  rw [exhaust,Finset.card_empty] at s
  have t := split (core U)
  omega

/-- In a sufficiently large counterexample, a minimum convex 181-gon
has a genuine nonempty fourth layer after three successive peelings. -/
theorem deep_minimal_shell :
    ∃N : ℕ,∀V : Finset Pt,N≤V.card → GeneralPosition V →
      (∀H : Finset Pt,H.card=6 → ¬IsHole V H) →
      ∃U : Finset Pt,IsIsland V U ∧ (layer U).card=181 ∧ (core (core (core U))).Nonempty ∧
        ∀B⊆V,B.card=181 → ConvexPosition B → (Valtr.extra V (layer U)).card≤(Valtr.extra V B).card := by
  obtain ⟨N,start⟩ := large_convex_subset (d:=2) (by decide) 181
  refine ⟨N,fun V big gp none => ?_⟩
  obtain ⟨Y,yv,size,cv,minimal⟩ := Valtr.minimal_shell V 181 (start V big gp)
  let U := V.filter (·∈convexHull ℝ (Y:Set Pt))
  have yu : Y⊆U := fun x hx => mem_filter.mpr ⟨yv hx,subset_convexHull ℝ _ hx⟩
  have hull : convexHull ℝ (U:Set Pt)=convexHull ℝ (Y:Set Pt) := by
    apply le_antisymm _ (convexHull_mono (Finset.coe_subset.mpr yu))
    exact convexHull_min (fun x hx => (mem_filter.mp hx).2) (convex_convexHull ℝ _)
  have island : IsIsland V U := ⟨filter_subset ..,fun x hx zin => mem_filter.mpr ⟨hx,hull ▸ zin⟩⟩
  have outer : layer U=Y := by
    ext x
    change x∈U.filter (·∈(convexHull ℝ (U:Set Pt)).extremePoints ℝ) ↔ x∈Y
    rw [mem_filter,hull]
    exact ⟨fun h => extremePoints_convexHull_subset h.2,fun h => ⟨yu h,cv x h⟩⟩
  refine ⟨U,island,outer ▸ size,?_,outer ▸ minimal⟩
  by_contra h
  have bad := three_layers_bound island none (Finset.not_nonempty_iff_eq_empty.mp h)
  rw [outer,size] at bad
  omega

end
end ConvexHoles.Hexagon
