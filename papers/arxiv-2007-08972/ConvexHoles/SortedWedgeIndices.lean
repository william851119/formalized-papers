import ConvexHoles.ThreeSectorFan
import ConvexHoles.WedgeOccupantSectors
import Mathlib.Order.Interval.Finset.Fin

namespace ConvexHoles
open Finset
open scoped Classical
noncomputable section

/-- Forward rays ordered from the top to the bottom of the dividing line. -/
structure ForwardOrder (A : Finset (Space 2)) (c : Space 2) where
  point : Fin (forwardRays A c).card ≃ ↥(forwardRays A c)
  descending : StrictAnti (fun i=>raySlope c (point i).val)

theorem forward_order {A : Finset (Space 2)} {c : Space 2}
    (gp : GeneralPosition A) (ca : c∈A) : Nonempty (ForwardOrder A c) := by
  have inj : Set.InjOn (fun x=> -raySlope c x) (forwardRays A c : Set _) := by
    intro p hp q hq eq
    apply not_ne_iff.mp
    intro ne
    exact raySlope_ne gp ca (mem_filter.mp hp).1 (mem_filter.mp hq).1
      (mem_filter.mp hp).2.ne (mem_filter.mp hq).2.ne ne (neg_injective eq)
  obtain ⟨e,strict⟩ := sorted_labeling (forwardRays A c) (fun x=> -raySlope c x) inj rfl
  exact ⟨⟨e,fun i j ij=>neg_lt_neg_iff.mp (strict ij)⟩⟩

namespace ForwardOrder
variable {A B : Finset (Space 2)} {c : Space 2} (F : ForwardOrder A c)

def ray (i : Fin (forwardRays A c).card) : Space 2 := (F.point i).val

theorem right (i) : c 0<F.ray i 0 := (mem_filter.mp (F.point i).property).2
theorem mem_left (i) : F.ray i∈A := (mem_filter.mp (F.point i).property).1

/-- The number of strict higher-slope rays is the ray's zero-based position. -/
theorem index_ray (i) : wedgeIndex A c (F.ray i)=i.val := by
  let emb := F.point.toEmbedding.trans (Function.Embedding.subtype _)
  have eq : (forwardRays A c).filter (fun a=>raySlope c (F.ray i)<raySlope c a)=(Iio i).map emb := by
    ext a
    constructor
    · intro mem
      obtain ⟨ar,above⟩ := mem_filter.mp mem
      let j := F.point.symm ⟨a,ar⟩
      have val : F.ray j=a := congrArg Subtype.val (F.point.apply_symm_apply _)
      exact mem_map.mpr ⟨j,mem_Iio.mpr (F.descending.lt_iff_gt.mp (show raySlope c (F.ray i)<raySlope c (F.ray j) by rwa [val])),val⟩
    · intro mem
      obtain ⟨j,ji,rfl⟩ := mem_map.mp mem
      exact mem_filter.mpr ⟨(F.point j).property,F.descending (mem_Iio.mp ji)⟩
  change ((forwardRays A c).filter _).card=i.val
  rw [eq,card_map,Fin.card_Iio]

theorem below_iff (i) (x : Space 2) :
    raySlope c x<raySlope c (F.ray i) ↔ i.val<wedgeIndex A c x := by
  let upper (z : Space 2) := (forwardRays A c).filter (fun a=>raySlope c z<raySlope c a)
  have cardRay : (upper (F.ray i)).card=i.val := F.index_ray i
  change _ ↔ i.val<(upper x).card
  rw [←cardRay]
  constructor
  · intro below
    apply card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_,?_⟩)
    · exact fun a ha=>mem_filter.mpr ⟨(mem_filter.mp ha).1,below.trans (mem_filter.mp ha).2⟩
    · intro eq
      have mem : F.ray i∈upper x := mem_filter.mpr ⟨(F.point i).property,below⟩
      have self : F.ray i∈upper (F.ray i) := eq ▸ mem
      exact (lt_irrefl (raySlope c (F.ray i))) (mem_filter.mp self).2
  · intro smaller
    by_contra! le
    apply smaller.not_ge
    exact card_le_card (show upper x⊆upper (F.ray i) from fun a ha=>
      mem_filter.mpr ⟨(mem_filter.mp ha).1,le.trans_lt (mem_filter.mp ha).2⟩)

/-- A block of consecutive interior sectors is a convex angular window.
The zero-based ray indices l,h include precisely sectors l+1 through h. -/
theorem right_window_iff (gp : GeneralPosition (A∪B)) (ca : c∈A)
    (sep : ∀a∈A,∀b∈B,a 0<b 0) {l h : Fin (forwardRays A c).card} (lt : l<h)
    {z : Space 2} (zb : z∈B) :
    z∈planarWedge c (F.ray h) (F.ray l) ↔ l.val<wedgeIndex A c z ∧ wedgeIndex A c z≤h.val := by
  have zr := sep c ca z zb
  have off (i) : raySlope c z≠raySlope c (F.ray i) :=
    raySlope_ne gp (mem_union_left B ca) (mem_union_right A zb) (mem_union_left B (F.mem_left i))
      zr.ne (F.right i).ne (fun eq=>(sep _ (F.mem_left i) z zb).ne (congrArg (fun x : Space 2=>x 0) eq.symm))
  rw [wedge_as_slope_interval (F.right h) (F.right l) zr (F.descending lt)]
  have hi : raySlope c (F.ray h)≤raySlope c z ↔ wedgeIndex A c z≤h.val :=
    by simpa only [not_lt] using not_congr (F.below_iff h z)
  have lo : raySlope c z≤raySlope c (F.ray l) ↔ l.val<wedgeIndex A c z := by
    rw [←F.below_iff]
    exact ⟨fun le=>lt_of_le_of_ne le (off l),le_of_lt⟩
  tauto

/-- The left points in the same window are the apex and its contiguous
list of bounding and interior rays. -/
theorem left_window (ca : c∈A) {l h : Fin (forwardRays A c).card} (lt : l<h) :
    A.filter (·∈planarWedge c (F.ray h) (F.ray l))=
      insert c ((Icc l h).map (F.point.toEmbedding.trans (Function.Embedding.subtype _))) := by
  ext x
  constructor
  · intro xm
    obtain ⟨xa,xw⟩ := mem_filter.mp xm
    rcases critical_wedge_forward (LinearEquiv.refl ℝ (Space 2)) (F.right h) (F.right l) xw with xc|xr
    · exact mem_insert.mpr (.inl xc)
    change c 0<x 0 at xr
    let j := F.point.symm ⟨x,mem_filter.mpr ⟨xa,xr⟩⟩
    have val : F.ray j=x := congrArg Subtype.val (F.point.apply_symm_apply _)
    obtain ⟨low,high⟩ := (wedge_as_slope_interval (F.right h) (F.right l) xr (F.descending lt)).mp xw
    rw [←val] at low high
    exact mem_insert_of_mem (mem_map.mpr ⟨j,mem_Icc.mpr
      ⟨F.descending.le_iff_ge.mp high,F.descending.le_iff_ge.mp low⟩,val⟩)
  · intro mem
    rcases mem_insert.mp mem with rfl|mapped
    · exact mem_filter.mpr ⟨ca,(wedge_vertices ..).1⟩
    obtain ⟨j,lj,rfl⟩ := mem_map.mp mapped
    obtain ⟨lo,hi⟩ := mem_Icc.mp lj
    exact mem_filter.mpr ⟨F.mem_left j,(wedge_as_slope_interval (F.right h) (F.right l)
      (F.right j) (F.descending lt)).mpr ⟨F.descending.antitone hi,F.descending.antitone lo⟩⟩

theorem left_window_card (ca : c∈A) {l h : Fin (forwardRays A c).card} (lt : l<h) :
    (A.filter (·∈planarWedge c (F.ray h) (F.ray l))).card=h.val-l.val+2 := by
  rw [F.left_window ca lt,card_insert_of_notMem,card_map,Fin.card_Icc]
  · have order : l.val<h.val := lt
    omega
  · intro mem
    obtain ⟨j,_,eq⟩ := mem_map.mp mem
    exact (F.right j).ne (congrArg (fun x : Space 2=>x 0) eq.symm)

/-- A rightmost interior left point is extreme after restricting to a
forward window. Every other selected left point was already extreme. -/
theorem left_window_convex (ca : c∈A)
    (last : ∀a∈A,a∉(convexHull ℝ (A:Set _)).extremePoints ℝ → a 0≤c 0)
    {l h : Fin (forwardRays A c).card} (lt : l<h) :
    ConvexPosition (A.filter (·∈planarWedge c (F.ray h) (F.ray l))) := by
  let D := A.filter (·∈planarWedge c (F.ray h) (F.ray l))
  have cc : c∈D := mem_filter.mpr ⟨ca,(wedge_vertices ..).1⟩
  have forward (x) (xd : x∈D) (ne : x≠c) : c 0<x 0 :=
    (critical_wedge_forward (LinearEquiv.refl ℝ (Space 2)) (F.right h) (F.right l) (mem_filter.mp xd).2).resolve_left ne
  intro x xd
  by_cases xc : x=c
  · subst x
    let f := -(EuclideanSpace.proj (𝕜:=ℝ) (ι:=Fin 2) 0).toLinearMap
    exact vertex_of_strict_max D f.toAffineMap cc (fun y yd ne=>neg_lt_neg (forward y yd ne))
  · have extreme : x∈(convexHull ℝ (A:Set _)).extremePoints ℝ := by
      by_contra notext
      exact (forward x xd xc).not_ge (last x (mem_filter.mp xd).1 notext)
    exact inter_extremePoints_subset_extremePoints_of_subset
      (convexHull_mono (𝕜:=ℝ) (coe_subset.mpr (filter_subset ..)))
      ⟨subset_convexHull ℝ _ xd,extreme⟩

end ForwardOrder
end
end ConvexHoles
