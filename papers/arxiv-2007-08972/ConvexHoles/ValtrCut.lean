import ConvexHoles.ValtrShell
import ConvexHoles.SlabCount

namespace ConvexHoles.Valtr
open Finset Set
open scoped Classical
noncomputable section

variable {d : ℕ} {V Y : Finset (Space d)}

private theorem in_original_hull {x : Space d} (h : x∈Y∪extra V Y) :
    x∈convexHull ℝ (Y:Set _) :=
  (mem_union.mp h).elim (fun y => subset_convexHull ℝ _ y) (fun e => (extra_mem.mp e).2.1)

private theorem shell_subset (yv : Y⊆V) : Y∪extra V Y⊆V :=
  Finset.union_subset yv (fun _ h => (extra_mem.mp h).1)

private def onPlane (V Y : Finset (Space d)) (f : Space d →ₗ[ℝ] ℝ) (t : ℝ) :=
  (Y∪extra V Y).filter (fun x => f x=t)

private def abovePlane (Y : Finset (Space d)) (f : Space d →ₗ[ℝ] ℝ) (t : ℝ) :=
  Y.filter (fun x => t<f x)

/-- A supporting plane of the inner points gives an empty convex configuration
on its outer side, including every point of the shell on the plane. -/
private theorem cut_is_hole [NeZero d] (gp : GeneralPosition V) (yv : Y⊆V)
    (outer : ConvexPosition Y) (f : Space d →ₗ[ℝ] ℝ) (nz : f≠0) (t : ℝ)
    (lower : ∀ x∈extra V Y, f x≤t) :
    IsHole V (onPlane V Y f t ∪ abovePlane Y f t) := by
  let G := onPlane V Y f t
  let U := abovePlane Y f t
  have gv : G⊆V := (filter_subset ..).trans (shell_subset yv)
  have uy : U⊆Y := filter_subset ..
  have inside : (G:Set (Space d))⊆convexHull ℝ (Y:Set _) :=
    fun _ h => in_original_hull (mem_filter.mp h).1
  have flat : ∀x∈G,f x=t := fun _ h => (mem_filter.mp h).2
  have above : ∀x∈U,t<f x := fun _ h => (mem_filter.mp h).2
  have card : G.card≤d := plane_card_le gp (shell_subset yv) f nz t
  have cv := cut_convex_position f t outer (small_convex_position gp gv (by omega)) inside uy flat above
  apply empty_cut f t outer gv (uy.trans yv) _ cv _ lower
  · intro x hx eq
    exact mem_filter.mpr ⟨mem_union_right _ hx,eq⟩
  · intro x hx
    exact (mem_union.mp hx).elim (fun h => inside h) (fun h => subset_convexHull ℝ _ (uy h))
  · intro x hx
    exact (mem_union.mp hx).elim (fun h => (flat x h).ge) (fun h => (above x h).le)

private theorem trim_hole {A : Finset (Space d)} (hole : IsHole V A) {m : ℕ} (h : m≤A.card) :
    ∃B : Finset (Space d),B.card=m ∧ IsHole V B := by
  obtain ⟨B,sub,card⟩ := exists_subset_card_eq h
  exact ⟨B,card,hole.subset_vertices sub⟩

/-- If the inner points fit in a single hyperplane, the two closed
halfspaces cover the shell, so one contains at least half its vertices. -/
theorem few_inner [NeZero d] (gp : GeneralPosition V) (yv : Y⊆V) (outer : ConvexPosition Y)
    (size : Y.card=4*d+1) (few : (extra V Y).card≤d) :
    ∃B : Finset (Space d),B.card=2*d+1 ∧ IsHole V B := by
  have sub : extra V Y⊆V := fun _ h => (extra_mem.mp h).1
  have fit := Finset.card_le_card yv
  obtain ⟨A,za,av,eq⟩ := exists_subsuperset_card_eq sub few (show d≤V.card by omega)
  obtain ⟨f,t,nz,face,_⟩ := supporting_facet (Nat.pos_of_ne_zero (NeZero.ne d)) gp av eq.ge
  have all : A.filter (fun z => f z=t)=A := eq_of_subset_of_card_le (filter_subset ..) (by omega)
  have plane (x) (h : x∈extra V Y) : f x=t := (filter_eq_self.mp all) x (za h)
  let H := onPlane V Y f t∪abovePlane Y f t
  let J := onPlane V Y (-f) (-t)∪abovePlane Y (-f) (-t)
  have hH : IsHole V H := cut_is_hole gp yv outer f nz t (fun x hx => (plane x hx).le)
  have hJ : IsHole V J := cut_is_hole gp yv outer (-f) (neg_ne_zero.mpr nz) (-t)
    (fun x hx => by simp [plane x hx])
  have cover : Y ⊆ H∪J := by
    intro x hx
    rcases lt_trichotomy (f x) t with low|flat|above
    · exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨hx,by simpa using low⟩))
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨mem_union_left _ hx,flat⟩))
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hx,above⟩))
  have tot := (Finset.card_le_card cover).trans (card_union_le H J)
  by_cases large : 2*d+1≤H.card
  · exact trim_hole hH large
  · exact trim_hole hJ (by omega)

/-- If at least d inner points remain, an exposed facet gives the d
new vertices. Minimality of the shell forces at least d+1 old vertices
on the outer side of this facet. -/
theorem many_inner [NeZero d] (gp : GeneralPosition V) (yv : Y⊆V) (outer : ConvexPosition Y)
    (minimal : ∀ B⊆V, B.card=Y.card → ConvexPosition B → (extra V Y).card≤(extra V B).card)
    (many : d≤(extra V Y).card) :
    ∃ B : Finset (Space d),B.card=2*d+1 ∧ IsHole V B := by
  let Z := extra V Y
  have zv : Z⊆V := fun _ h => (extra_mem.mp h).1
  have pos := Nat.pos_of_ne_zero (NeZero.ne d)
  obtain ⟨f,t,nz,size,lower⟩ := supporting_facet pos gp zv many
  let F := Z.filter fun z => f z=t
  let U := abovePlane Y f t
  have fz : F⊆Z := filter_subset ..
  have fc : F.card=d := size
  have fv : F⊆V := fz.trans zv
  have uy : U⊆Y := filter_subset ..
  have flat (x) (hx : x∈F) : f x=t := (mem_filter.mp hx).2
  have allPlane : F=V.filter (fun x => f x=t) := by
    apply Finset.eq_of_subset_of_card_le (fun x hx => mem_filter.mpr ⟨fv hx,flat x hx⟩)
    exact (plane_card_le gp (Finset.Subset.refl V) f nz t).trans fc.ge
  have away (x) (hx : x∈Y) : f x≠t := by
    intro eq
    have h : x∈F := allPlane ▸ mem_filter.mpr ⟨yv hx,eq⟩
    exact (extra_mem.mp (fz h)).2.2 hx
  have above (x) (hx : x∈U) : t<f x := (mem_filter.mp hx).2
  have below (x) (hx : x∈Y\U) : f x<t := by
    obtain ⟨hy,no⟩ := mem_sdiff.mp hx
    exact lt_of_le_of_ne (le_of_not_gt (fun e => no (mem_filter.mpr ⟨hy,e⟩))) (away x hy)
  have nonempty : U.Nonempty := by
    by_contra empty
    have low : convexHull ℝ (Y:Set (Space d)) ⊆ {z | f z<t} := by
      apply convexHull_min _ (convex_halfSpace_lt f.isLinear t)
      intro x hx
      exact below x (mem_sdiff.mpr ⟨hx,fun h => empty ⟨x,h⟩⟩)
    obtain ⟨a,ha⟩ := Finset.card_pos.mp (show 0<F.card by omega)
    exact (low (extra_mem.mp (fz ha)).2.1).ne (flat a ha)
  have large : d<U.card := by
    by_contra! small
    obtain ⟨G,gf,gc⟩ := exists_subset_card_eq (show U.card≤F.card by omega)
    let D := Y\U
    have dy : D⊆Y := sdiff_subset
    have gv := gf.trans fv
    have inside : (G:Set (Space d)) ⊆ convexHull ℝ (Y:Set _) :=
      fun _ h => (extra_mem.mp (fz (gf h))).2.1
    have cv := cut_convex_position (-f) (-t) outer (small_convex_position gp gv (by omega))
      inside dy (fun x h => by simp [flat x (gf h)]) (fun x h => by simpa using below x h)
    have dis : Disjoint G D := Finset.disjoint_left.mpr (fun x hx dx => (extra_mem.mp (fz (gf hx))).2.2 (dy dx))
    have sizeB : (G∪D).card=Y.card := by
      rw [card_union_of_disjoint dis,gc,show D.card=Y.card-U.card from card_sdiff_of_subset uy]
      have h := Finset.card_le_card uy
      omega
    have min := minimal (G∪D) (Finset.union_subset gv (dy.trans yv)) sizeB cv
    obtain ⟨a,ha⟩ := card_pos.mp (gc ▸ Finset.card_pos.mpr nonempty : 0<G.card)
    apply (fewer_extra outer (B:=G∪D) _ (mem_union_left _ ha) (fz (gf ha))).not_ge min
    intro x hx
    exact (mem_union.mp hx).elim (fun h => inside h) (fun h => subset_convexHull ℝ _ (dy h))
  have dis : Disjoint F U := Finset.disjoint_left.mpr (fun x hx ux => (above x ux).ne' (flat x hx))
  have inc : F∪U⊆onPlane V Y f t∪U := by
    apply Finset.union_subset_union_left
    intro x hx
    exact mem_filter.mpr ⟨mem_union_right _ (fz hx),flat x hx⟩
  have total := Finset.card_le_card inc
  rw [card_union_of_disjoint dis,fc] at total
  exact trim_hole (cut_is_hole gp yv outer f nz t lower) (by change 2*d+1≤(onPlane V Y f t∪U).card; omega)

/-- Valtr's minimum-shell argument from a convex set of 4d+1 vertices. -/
theorem hole_of_convex_subset [NeZero d] (gp : GeneralPosition V)
    (start : ∃Y⊆V,Y.card=4*d+1 ∧ ConvexPosition Y) :
    ∃B : Finset (Space d),B.card=2*d+1 ∧ IsHole V B := by
  obtain ⟨Y,yv,size,outer,min⟩ := minimal_shell V _ start
  rcases le_total (extra V Y).card d with few|many
  · exact few_inner gp yv outer size few
  · exact many_inner gp yv outer (fun B bv sz => min B bv (sz.trans size)) many

end
end ConvexHoles.Valtr
