import ConvexHoles.HexagonFacets
import ConvexHoles.HexagonCap

namespace ConvexHoles.Hexagon
open Finset
open scoped Classical
noncomputable section

private theorem edge_extreme_pair {V Q : Finset Pt} (gp : GeneralPosition V) (qv : Q⊆V)
    {a b : Pt} (ha : a∈Q) (hb : b∈Q) (ab : a≠b)
    (side : ∀z∈Q,0≤planarOrientation a b z) :
    a∈(convexHull ℝ (Q:Set Pt)).extremePoints ℝ ∧ b∈(convexHull ℝ (Q:Set Pt)).extremePoints ℝ := by
  have pos (z) (hz : z∈Q) (za : z≠a) (zb : z≠b) : 0<orientationHeight a b z := by
    rw [orientationHeight_apply]
    exact (side z hz).lt_of_ne (orientation_nonzero gp (qv ha) (qv hb) (qv hz) ab za.symm zb.symm).symm
  exact ⟨edge_vertex ha ab (orientationHeight a b) (by simp) (by simp) pos,
    edge_vertex hb ab.symm (orientationHeight a b) (by simp) (by simp) (fun z hz zb za => pos z hz za zb)⟩

/-- The three outer points beyond one supporting edge cannot be exactly
the three beyond its successor. The three consecutive inner vertices
would replace that same triple in the minimum outer polygon. -/
theorem successive_supports_differ {V A : Finset Pt} (gp : GeneralPosition V)
    (av : A⊆V) (outer : ConvexPosition A) (non : A.Nonempty)
    (minimal : ∀Z⊆V,Z.card=A.card → ConvexPosition Z → (Valtr.extra V A).card≤(Valtr.extra V Z).card)
    {u v w : Pt} (ori : 0<planarOrientation u v w)
    (inner : ∀z∈({u,v,w}:Finset Pt),z∈Valtr.extra V A)
    (first : (A.filter (fun z => planarOrientation u v z<0)).card=3)
    (next : (A.filter (fun z => planarOrientation v w z<0)).card=3) :
    ∃z∈A,planarOrientation u v z<0 ∧ 0≤planarOrientation v w z := by
  let E := A.filter (fun z => planarOrientation u v z<0)
  let F := A.filter (fun z => planarOrientation v w z<0)
  by_contra! none
  have ef : E=F := eq_of_subset_of_card_le
    (fun z hz => mem_filter.mpr ⟨(mem_filter.mp hz).1,none z (mem_filter.mp hz).1 (mem_filter.mp hz).2⟩)
    (by change F.card≤E.card; exact next.trans first.symm |>.le)
  let H : Finset Pt := {u,v,w}
  let R := A \ E
  let Z := R∪H
  have zv : Z⊆V := union_subset (sdiff_subset.trans av) (fun z hz => (Valtr.extra_mem.mp (inner z hz)).1)
  have loc : (Z:Set Pt)⊆convexHull ℝ (A:Set Pt) := by
    intro z hz
    exact (mem_union.mp hz).elim (fun t => subset_convexHull ℝ _ (mem_sdiff.mp t).1)
      (fun t => (Valtr.extra_mem.mp (inner z t)).2.1)
  have U : u∈Z := mem_union_right _ (by simp [H])
  have W : w∈Z := mem_union_right _ (by simp [H])
  have V' : v∈Z := mem_union_right _ (by simp [H])
  have diff : u≠v ∧ u≠w ∧ v≠w := by
    refine ⟨?_,?_,?_⟩ <;> rintro rfl <;> simp [planarOrientation,mul_comm] at ori
  have est := edge_extreme_pair gp zv U V' diff.1 (by
    intro z hz
    rcases mem_union.mp hz with r|h
    · exact le_of_not_gt (fun neg => (mem_sdiff.mp r).2 (mem_filter.mpr ⟨(mem_sdiff.mp r).1,neg⟩))
    · simp only [H,mem_insert,mem_singleton] at h
      rcases h with e|e|e <;> rw [e] <;> first | simp | exact ori.le)
  have second := edge_extreme_pair gp zv V' W diff.2.2 (by
    intro z hz
    rcases mem_union.mp hz with r|h
    · have ex := (mem_sdiff.mp r).2
      rw [ef] at ex
      exact le_of_not_gt (fun neg => ex (mem_filter.mpr ⟨(mem_sdiff.mp r).1,neg⟩))
    · simp only [H,mem_insert,mem_singleton] at h
      rcases h with e|e|e <;> rw [e] <;> first | simp | exact orientation_cyclic u v w ▸ ori.le)
  have cv : ConvexPosition Z := by
    intro z hz
    rcases mem_union.mp hz with old|new
    · exact inter_extremePoints_subset_extremePoints_of_subset (convexHull_min loc (convex_convexHull ℝ _))
        ⟨subset_convexHull ℝ _ hz,outer z (mem_sdiff.mp old).1⟩
    · simp only [H,mem_insert,mem_singleton] at new
      rcases new with e|e|e <;> rw [e]
      exacts [est.1,est.2,second.2]
  have dis : Disjoint R H := disjoint_left.mpr (fun z hr hh => (Valtr.extra_mem.mp (inner z hh)).2.2 (mem_sdiff.mp hr).1)
  have small := strict_replacement av outer non minimal zv loc ⟨u,U,(Valtr.extra_mem.mp (inner u (by simp))).2.2⟩ cv
  have cardH : H.card=3 := by simp [H,diff.1,diff.2.1,diff.2.2]
  have cardE : E.card=3 := first
  have ea : E⊆A := filter_subset ..
  have count : Z.card=A.card-E.card+H.card := (card_union_of_disjoint dis).trans
    (congrArg (· + H.card) (card_sdiff_of_subset ea))
  have := card_le_card ea
  omega

end
end ConvexHoles.Hexagon
