import ConvexHoles.ConeFiveSix
import ConvexHoles.CriticalReduction
import ConvexHoles.ThreeWindowTypes

namespace ConvexHoles
open Finset
open scoped Classical
noncomputable section

/-- In a convex three-sector window of at least four right points,
small windows are certified directly. Keeping the first six right points
in a larger window contradicts the five-versus-six vertex-cone result. -/
theorem three_wedge_bound_from_cone
    (four : FiniteWedgeBound 5 4 true false) (five : FiniteWedgeBound 5 5 true false)
    {A B : Finset (Space 2)} {c : Space 2} (ca : c∈A) (gp : GeneralPosition (A∪B))
    (L : Space 2 →ₗ[ℝ] ℝ) (sep : ∀a∈A,∀b∈B,L a<L b)
    (none : ¬(dividedHoles A B).Nonempty) : ThreeWindowBound A B c := by
  intro a aa b ba u ua v va ac bc ab cu cv uv sub adj size left many
  let W := planarWedge c a b
  let C := A.filter (·∈W)
  let D := B.filter (·∈W)
  have cs : C⊆A := filter_subset ..
  have ds : D⊆B := filter_subset ..
  have csize : C.card=5 := size
  have eligible : 4≤D.card := many
  have apex : c∈C := mem_filter.mpr ⟨ca,(wedge_vertices ..).1⟩
  have gp' := generalPosition_subset gp (union_subset_union cs ds)
  have order (x) (xc : x∈C) (y) (yd : y∈D) := sep x (cs xc) y (ds yd)
  have noD : ¬(dividedHoles C D).Nonempty := fun hit=>none (hit.mono
    (divided_holes_convex_restriction A B W (convex_planarWedge ..)))
  by_cases big : 6≤D.card
  · obtain ⟨F,fd,card,keep⟩ := trim_right_side C D ⟨c,apex⟩ 6 big L order
    have cone : AllInVertexCone C F c :=
      ⟨a,mem_filter.mpr ⟨aa,(wedge_vertices ..).2.1⟩,b,mem_filter.mpr ⟨ba,(wedge_vertices ..).2.2⟩,
        ac,bc,ab,fun x hx=>(mem_union.mp hx).elim (fun m=>(mem_filter.mp m).2) (fun m=>(mem_filter.mp (fd m)).2)⟩
    exact False.elim (noD ((five_six_vertex_cone (generalPosition_subset gp' (union_subset_union_right fd))
      csize card left L (fun x xc y yf=>order x xc y (fd yf)) apex cone).mono keep))
  have fin : FiniteWedgeBound C.card D.card true false := by
    rw [csize]
    rcases show D.card=4 ∨ D.card=5 by omega with sz|sz
    · exact sz ▸ four
    · exact sz ▸ five
  have rule := geometric_wedge_from_finite C D gp' true false fin (fun _=>left)
    (card_pos.mp (by omega)) L order noD c u v apex
    (mem_filter.mpr ⟨ua,sub (wedge_vertices c u v).2.1⟩)
    (mem_filter.mpr ⟨va,sub (wedge_vertices c u v).2.2⟩)
    cu cv uv (fun x hx=>adj x (cs hx)) (by simp)
  have eq : D.filter (·∈planarWedge c u v)=B.filter (·∈planarWedge c u v) := by
    ext x
    simp only [D,mem_filter]
    exact ⟨fun ⟨⟨h,_⟩,j⟩=>⟨h,j⟩,fun ⟨h,j⟩=>⟨⟨h,sub j⟩,j⟩⟩
  rw [eq] at rule
  exact rule

end
end ConvexHoles
