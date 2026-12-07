import ConvexHoles.UpperWindowSectors
import ConvexHoles.MixedFourWedge
import ConvexHoles.UniqueHeavyWedge

namespace ConvexHoles.ForwardOrder
open Finset
open scoped Classical
noncomputable section

/-- The upper terminal inequality of Proposition 22, in terms of the
actual ordered wedge fibers. The fourth ray may end a reflex sweep. -/
theorem four_upper_mass (sixFive : FiniteWedgeBound 6 5 false false)
    (fiveFive : FiniteWedgeBound 5 5 true false)
    {A B : Finset (Space 2)} {c : Space 2} (F : ForwardOrder A c)
    (gp : GeneralPosition (A∪B)) (ca : c∈A) (sep : ∀a∈A,∀b∈B,a 0<b 0)
    (inj : Set.InjOn (fun x : Space 2=>x 0) ((A∪B : Finset _):Set _))
    (inner : c∉(convexHull ℝ (A:Set _)).extremePoints ℝ)
    (last : ∀a∈A,a∉(convexHull ℝ (A:Set _)).extremePoints ℝ → a 0≤c 0)
    (crit : CriticalSplit A B) (na : ¬ConvexPosition A) (two : (outerIn B A).card=2)
    (rightSize : 5≤B.card) (none : ¬(dividedHoles A B).Nonempty)
    (room : 4≤(forwardRays A c).card) {i : ℕ} (index : i<4)
    (heavy : 3≤(wedgeOccupants A B c i).card) :
    (∑j∈range 4,(wedgeOccupants A B c j).card)≤4 := by
  let L := (EuclideanSpace.proj (𝕜:=ℝ) (ι:=Fin 2) 0).toLinearMap
  let h : Fin (forwardRays A c).card := ⟨3,by omega⟩
  let z : Fin (forwardRays A c).card := ⟨0,by omega⟩
  let v := F.ray h
  have vr : c 0<v 0 := F.right h
  have gpA := generalPosition_subset gp (Finset.subset_union_left (s₁:=A) (s₂:=B))
  have ib : Set.InjOn L (B:Set _) := inj.mono (coe_subset.mpr Finset.subset_union_right)
  have clear (a) (aa : a∈A) (ne : a≠c) : a 0≠c 0 := fun e=>ne (inj (mem_union_left B aa) (mem_union_left B ca) e)
  obtain ⟨u,ua,ul,ut,back⟩ := F.upper_boundary gpA ca inner clear (show 0<(forwardRays A c).card by omega)
  obtain ⟨a,aa,b,ba,ac,bc,ab,adj,sub,fiber⟩ := F.upper_window_sector gp ca sep clear ua ul back h ut
    (show i≤h.val by change i≤3; omega)
  obtain ⟨T,tf,three,first⟩ := heavy_index_first_three gp ca sep inj inner crit na two rightSize none (by omega) heavy
  have tb : T⊆B := tf.trans (filter_subset ..)
  have tj (p) (pt : p∈T) := (mem_filter.mp (fiber ▸ tf pt)).2
  have cu : c≠u := fun eq=>ul.ne (congrArg (fun x : Space 2=>x 0) eq.symm)
  have vc : c≠v := fun eq=>vr.ne (congrArg (fun x : Space 2=>x 0) eq)
  have uv : u≠v := fun eq=>(ul.trans vr).ne (congrArg (fun x : Space 2=>x 0) eq)
  have diff := raySlope_ne gpA ca ua (F.mem_left h) ul.ne.symm vr.ne uv
  have sz : (A.filter (·∈upperWindow c u v)).card=6 := F.upper_left_card gpA ca clear ua ul back h
  have final : (B.filter (·∈upperWindow c u v)).card≤4 := by
    by_cases low : raySlope c u<raySlope c v
    · have cv : Convex ℝ (upperWindow c u v) := by rw [upperWindow,if_pos low]; exact convex_planarWedge ..
      exact claim_twenty_two_five sixFive A B gp L sep ib none _ sz
        (fun ex=>ex.mono (divided_holes_convex_restriction A B _ cv))
        (mem_filter.mpr ⟨ca,sub (wedge_vertices ..).1⟩) (mem_filter.mpr ⟨aa,sub (wedge_vertices ..).2.1⟩)
        (mem_filter.mpr ⟨ba,sub (wedge_vertices ..).2.2⟩) ac bc ab (fun x xm=>adj x (mem_filter.mp xm).1)
        sub T tb three tj first
    · obtain ⟨K⟩ := reflex_coordinates gpA ca ua (F.mem_left h) cu vc uv
      have eq : upperWindow c u v=reflexWedge c u v := if_neg low
      have fwd (x) (xa : x∈A) (xw : x∈reflexWedge c u v) (xc : x≠c) (xu : x≠u) (_ : x≠v) : c 0<x 0 := by
        by_contra! le
        have xl := le.lt_of_ne (clear x xa xc)
        have sides := (upperWindow_backward ul vr xl diff).mp (eq ▸ xw)
        exact raySlope_ne gpA ca xa ua xl.ne.symm ul.ne.symm xu (sides.antisymm (back x xa xl))
      rw [eq] at sz ⊢
      exact mixed_four_wedge_count sixFive fiveFive gp L sep ib none K ca ua cu ul vr fwd last sz aa ba ac bc ab
        (eq ▸ sub) adj T tb three tj first
  rw [F.upper_right_card gpA ca (sep c ca) ua ul h] at final
  exact final

end
end ConvexHoles.ForwardOrder
