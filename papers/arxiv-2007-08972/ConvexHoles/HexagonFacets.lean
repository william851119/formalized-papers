import ConvexHoles.HexagonLayers
import ConvexHoles.ValtrCut

namespace ConvexHoles.Hexagon
open Finset
open scoped Classical
noncomputable section

/-- On the exterior side of every edge of the second convex layer of a
minimal polygon there are at least three outer vertices (Nicolás, Theorem 1).
In a configuration with no six-hole there must be exactly three. -/
theorem three_beyond_support {V Y : Finset Pt} (gp : GeneralPosition V) (yv : Y⊆V)
    (outer : ConvexPosition Y)
    (minimal : ∀ B⊆V,B.card=Y.card → ConvexPosition B → (Valtr.extra V Y).card≤(Valtr.extra V B).card)
    (none : ∀H : Finset Pt,H.card=6 → ¬IsHole V H)
    (f : Pt →ₗ[ℝ] ℝ) (nz : f≠0) (t : ℝ) (lower : ∀ z∈Valtr.extra V Y,f z≤t)
    (edge : ((Valtr.extra V Y).filter (fun x => f x=t)).card=2) :
    (Y.filter (fun x => t<f x)).card=3 := by
  let Z := Valtr.extra V Y
  let F := Z.filter (fun x => f x=t)
  let U := Y.filter (fun x => t<f x)
  let D := Y\U
  have zv : Z⊆V := fun _ h => (Valtr.extra_mem.mp h).1
  have fz : F⊆Z := filter_subset ..
  have fv := fz.trans zv
  have fc : F.card=2 := edge
  have uy : U⊆Y := filter_subset ..
  have dy : D⊆Y := sdiff_subset
  have flat : ∀x∈F,f x=t := fun _ h => (mem_filter.mp h).2
  have inside : (F:Set Pt)⊆convexHull ℝ (Y:Set Pt) := fun _ h => (Valtr.extra_mem.mp (fz h)).2.1
  have allPlane : F=V.filter (fun x => f x=t) := by
    apply eq_of_subset_of_card_le (fun x hx => mem_filter.mpr ⟨fv hx,flat x hx⟩)
    exact (plane_card_le gp (Finset.Subset.refl V) f nz t).trans fc.ge
  have below (x) (hx : x∈D) : f x<t := by
    obtain ⟨hy,no⟩ := mem_sdiff.mp hx
    apply lt_of_le_of_ne (le_of_not_gt (fun e => no (mem_filter.mpr ⟨hy,e⟩)))
    intro eq
    have z : x∈F := allPlane ▸ mem_filter.mpr ⟨yv hy,eq⟩
    exact (Valtr.extra_mem.mp (fz z)).2.2 hy
  have above : ∀x∈U,t<f x := fun _ h => (mem_filter.mp h).2
  have dne : U.Nonempty := by
    by_contra none
    have sub : (Y:Set Pt)⊆f ⁻¹' Set.Iio t := fun x hx =>
      below x (mem_sdiff.mpr ⟨hx,fun h => none ⟨x,h⟩⟩)
    obtain ⟨a,ha⟩ := card_pos.mp (by omega : 0<F.card)
    exact (show f a<t from convexHull_min sub ((convex_Iio _).affine_preimage f.toAffineMap) (inside ha)).ne (flat a ha)
  have many : 2<U.card := by
    by_contra! small
    obtain ⟨G,gf,count⟩ := exists_subset_card_eq (by omega : U.card≤F.card)
    have newcv := Valtr.cut_convex_position (-f) (-t) outer
      (Valtr.small_convex_position gp (gf.trans fv) (by omega))
      (fun x hx => inside (gf hx)) dy (fun x h => by simp [flat x (gf h)])
      (fun x h => by simpa using below x h)
    have dis : Disjoint G D := Finset.disjoint_left.mpr (fun x hx h => (Valtr.extra_mem.mp (fz (gf hx))).2.2 (dy h))
    have size : (G∪D).card=Y.card := by
      rw [card_union_of_disjoint dis,count,show D.card=Y.card-U.card from card_sdiff_of_subset uy]
      have := card_le_card uy
      omega
    obtain ⟨a,ha⟩ := card_pos.mp (count ▸ card_pos.mpr dne : 0<G.card)
    apply (Valtr.fewer_extra outer (B:=G∪D) _ (mem_union_left _ ha) (fz (gf ha))).not_ge
      (minimal (G∪D) (Finset.union_subset (gf.trans fv) (dy.trans yv)) size newcv)
    intro z h
    exact (mem_union.mp h).elim (fun e => inside (gf e)) (fun e => subset_convexHull ℝ _ (dy e))
  have fcpos := Valtr.small_convex_position gp fv (by omega)
  have cp := Valtr.cut_convex_position f t outer fcpos inside uy flat above
  have hole := Valtr.empty_cut f t outer fv (uy.trans yv)
    (fun x h => (mem_union.mp h).elim (fun e => inside e) (fun e => subset_convexHull ℝ _ (uy e))) cp
    (fun x h => (mem_union.mp h).elim (fun e => (flat x e).ge) (fun e => (above x e).le))
    lower (fun _ hx eq => mem_filter.mpr ⟨hx,eq⟩)
  have dis : Disjoint F U := Finset.disjoint_left.mpr (fun x h e => (above x e).ne' (flat x h))
  by_contra bad
  change U.card≠3 at bad
  have room : 6≤(F∪U).card := by rw [card_union_of_disjoint dis,fc]; omega
  obtain ⟨H,sub,sz⟩ := exists_subset_card_eq room
  exact none H sz (hole.subset_vertices sub)

end
end ConvexHoles.Hexagon
