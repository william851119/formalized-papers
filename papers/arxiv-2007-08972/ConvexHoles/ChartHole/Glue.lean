import ConvexHoles.ChartHole.Common
import ConvexHoles.PerspectiveHull

namespace ConvexHoles
open Set Finset
open scoped Classical
noncomputable section

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [DecidableEq E] [DecidableEq F]

omit [DecidableEq E] in
theorem chart_project_hull (f : E →L[ℝ] F) {T : Finset E} {y : E}
    (hy : y ∈ convexHull ℝ (T : Set E)) :
    f y ∈ convexHull ℝ ((T.image f : Finset F) : Set F) := by
  rw [Finset.coe_image]
  change f.toLinearMap y ∈ convexHull ℝ (f.toLinearMap '' (T : Set E))
  rw [← f.toLinearMap.image_convexHull]
  exact ⟨y,hy,rfl⟩

omit [DecidableEq E] in
/-- A hull point in the fiber of an extreme projection equals its unique selected lift. -/
theorem chart_vertex_fiber (f : E →L[ℝ] F) {T : Finset E} {A : Finset F}
    {x : F} {u y : E} (hA : T.image f ⊆ A)
    (vx : x ∈ (convexHull ℝ (A : Set F)).extremePoints ℝ)
    (fiber : ∀ q ∈ T, f q = x → q = u)
    (hy : y ∈ convexHull ℝ (T : Set E)) (fy : f y = x) : y = u := by
  let C := convexHull ℝ (A : Set F)
  let D : Set E := {q | f q ∈ C ∧ (f q = x → q = u)}
  have cv : Convex ℝ D := by
    apply convex_iff_openSegment_subset.mpr
    intro p hp q hq z hz
    obtain ⟨a,b,ap,bp,ab,rfl⟩ := hz
    have feq : f (a • p + b • q) = a • f p + b • f q := by simp
    refine ⟨feq ▸ (convex_convexHull ℝ _) hp.1 hq.1 ap.le bp.le ab, ?_⟩
    intro sf
    have both := (mem_extremePoints.mp vx).2 _ hp.1 _ hq.1
      ⟨a,b,ap,bp,ab,feq.symm.trans sf⟩
    rw [hp.2 both.1, hq.2 both.2, ← add_smul,ab,one_smul]
  have sub : (T : Set E) ⊆ D := fun q hq =>
    ⟨subset_convexHull ℝ _ (hA (mem_image_of_mem f hq)),fiber q hq⟩
  exact (convexHull_min sub cv hy).2 fy

/-- Taking a maximal lift over each projected vertex excludes all other points of
the child from every upward prism that uses those lifts. -/
theorem chart_choose_lifts (f : E →L[ℝ] F) (g : E →L[ℝ] ℝ) (e : E)
    (fe : f e = 0) (ge : 0 < g e) {S : Finset E} {A : Finset F}
    (hole : CleanHole (S.image f) A) :
    ∃ C : Finset E, C ⊆ S ∧ C.card = A.card ∧
      ∀ T ⊆ C, ∀ x ∈ S, x ∈ above e (convexHull ℝ (T : Set E)) → x ∈ T := by
  have pick (a : ↥A) : ∃ p ∈ S, f p = a ∧ ∀ q ∈ S, f q = a → g q ≤ g p := by
    obtain ⟨p,hp,ep⟩ := mem_image.mp (hole.1 a.property)
    let U := S.filter (fun v => f v = a)
    obtain ⟨q,hq,hmax⟩ := U.exists_max_image g ⟨p,mem_filter.mpr ⟨hp,ep⟩⟩
    exact ⟨q,(mem_filter.mp hq).1,(mem_filter.mp hq).2,fun z hz ez =>
      hmax z (mem_filter.mpr ⟨hz,ez⟩)⟩
  choose v vs vf vm using pick
  have vi : Function.Injective v := fun a b eq => Subtype.ext ((vf a).symm.trans ((congrArg f eq).trans (vf b)))
  let C := A.attach.image v
  have sub : C ⊆ S := by
    intro p hp
    obtain ⟨a,_,rfl⟩ := mem_image.mp hp
    exact vs a
  refine ⟨C,sub,by simp [C,card_image_of_injective _ vi],?_⟩
  intro T hT x hx hpr
  obtain ⟨y,hy,t,ht,ex⟩ := hpr
  have fxy : f x = f y := by rw [ex]; simp [fe]
  have proj : T.image f ⊆ A := by
    intro p hp
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
    obtain ⟨a,_,rfl⟩ := mem_image.mp (hT hq)
    rw [vf]
    exact a.property
  have hfy := chart_project_hull f hy
  have hfx : f x ∈ convexHull ℝ (A : Set F) :=
    fxy ▸ convexHull_mono (show (T.image f : Set F) ⊆ A from proj) hfy
  have ax := hole.2.2 _ (mem_image_of_mem f hx) hfx
  let a : ↥A := ⟨f x,ax⟩
  have unique (q) (hq : q ∈ T) (eq : f q = f x) : q = v a := by
    obtain ⟨b,_,rfl⟩ := mem_image.mp (hT hq)
    exact congrArg v (Subtype.ext ((vf b).symm.trans eq))
  have yv : y = v a := chart_vertex_fiber f proj (hole.2.1 _ ax) unique hy fxy.symm
  have top := vm a x hx rfl
  have eqg := congrArg g ex
  simp only [map_add,map_smul,smul_eq_mul,yv] at eqg
  have tz : t = 0 := by
    by_contra ne_
    nlinarith [mul_pos (lt_of_le_of_ne ht (Ne.symm ne_)) ge]
  have xy : x = y := by simpa [tz] using ex
  by_contra outside
  have small : T.image f ⊆ A.erase (f x) := by
    intro z hz
    refine mem_erase.mpr ⟨?_,proj hz⟩
    rintro rfl
    obtain ⟨q,hq,eq⟩ := mem_image.mp hz
    exact outside ((unique q hq eq).trans (yv.symm.trans xy.symm) ▸ hq)
  exact ((extreme_iff_not_in_erase ax).mp (hole.2.1 _ ax))
    (fxy ▸ convexHull_mono (show (T.image f : Set F) ⊆ A.erase (f x) from small) hfy)

theorem glue_clean_holes {d : ℕ} {L H : Finset (Space (d+1))}
    {A B : Finset (Space d)} (dis : Disjoint L H)
    (low : CleanHole (L.image (dropHeight d)) A)
    (high : CleanHole (H.image (dropHeight d)) B)
    (sepL : ∀ U ⊆ L, ∀ V ⊆ H, ∀ x ∈ L, x ∈ convexHull ℝ ((U ∪ V : Finset _) : Set _) →
      x ∈ above (axis d) (convexHull ℝ (U : Set _)))
    (sepH : ∀ U ⊆ L, ∀ V ⊆ H, ∀ x ∈ H, x ∈ convexHull ℝ ((U ∪ V : Finset _) : Set _) →
      x ∈ above (-(axis d)) (convexHull ℝ (V : Set _))) :
    ∃ C : Finset (Space (d+1)), C.card = A.card+B.card ∧ CleanHole (L∪H) C := by
  let g : Space (d+1) →L[ℝ] ℝ := EuclideanSpace.proj (Fin.last d)
  have fe : dropHeight d (axis d) = 0 := by
    ext i
    change axis d (Fin.castSucc i) = 0
    simp [axis,Fin.castSucc_ne_last]
  have ge : g (axis d) = 1 := by simp [g,axis,EuclideanSpace.proj]
  obtain ⟨U,uL,cu,pu⟩ := chart_choose_lifts (S:=L) (A:=A) (dropHeight d) g (axis d) fe (by rw [ge]; norm_num) low
  obtain ⟨V,vH,cv,pv⟩ := chart_choose_lifts (S:=H) (A:=B) (dropHeight d) (-g) (-(axis d))
    (by simp [fe]) (by simp [ge]) high
  have pull (T : Finset (Space (d+1))) (ht : T ⊆ U∪V) (x) (hx : x ∈ L∪H)
      (xh : x ∈ convexHull ℝ (T : Set _)) : x ∈ T := by
    let P := T∩U
    let Q := T∩V
    have parts : P∪Q = T := by
      ext y
      constructor
      · rintro h
        exact (mem_union.mp h).elim (fun h => (mem_inter.mp h).1) (fun h => (mem_inter.mp h).1)
      · intro h
        exact (mem_union.mp (ht h)).elim (fun u => mem_union_left Q (mem_inter.mpr ⟨h,u⟩))
          (fun v => mem_union_right P (mem_inter.mpr ⟨h,v⟩))
    have mix : x ∈ convexHull ℝ ((P∪Q : Finset _) : Set _) := parts.symm ▸ xh
    have pl : P ⊆ L := inter_subset_right.trans uL
    have qh : Q ⊆ H := inter_subset_right.trans vH
    rcases mem_union.mp hx with xl|xr
    · exact (mem_inter.mp (pu P inter_subset_right x xl (sepL P pl Q qh x xl mix))).1
    · exact (mem_inter.mp (pv Q inter_subset_right x xr (sepH P pl Q qh x xr mix))).1
  have subs : U∪V ⊆ L∪H := Finset.union_subset_union uL vH
  refine ⟨U∪V,by rw [card_union_of_disjoint (dis.mono uL vH),cu,cv],subs,?_,?_⟩
  · intro x hx
    apply (extreme_iff_not_in_erase hx).mpr
    intro h
    exact (mem_erase.mp (pull _ (erase_subset ..) x (subs hx) h)).1 rfl
  · exact pull _ Finset.Subset.rfl

end
end ConvexHoles
