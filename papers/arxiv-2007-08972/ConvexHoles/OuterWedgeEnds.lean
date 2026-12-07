import ConvexHoles.CriticalEdge
import ConvexHoles.CriticalInner
import ConvexHoles.WedgeOrder
import ConvexHoles.CriticalWedgeTotals

namespace ConvexHoles
open Finset
open scoped Classical
noncomputable section

/-- A forbidden sector with one backward and one forward boundary excludes
one end of the list of occupied directions on the dividing line. -/
theorem mixed_outer_end {A B : Finset (Space 2)} {c u v : Space 2}
    (ul : u 0<c 0) (vr : c 0<v 0) (va : v∈A) (apart : ∀p∈B,c 0<p 0)
    (distinct : raySlope c u≠raySlope c v)
    (empty : Disjoint (planarWedge c u v) (B:Set _)) :
    (wedgeOccupants A B c 0).card=0 ∨
      (wedgeOccupants A B c (forwardRays A c).card).card=0 := by
  have vR : v∈forwardRays A c := mem_filter.mpr ⟨va,vr⟩
  rcases lt_or_gt_of_ne distinct with uv|vu
  · left
    apply card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr ?_)
    intro p mem
    obtain ⟨pb,idx⟩ := mem_filter.mp mem
    have pr := apart p pb
    have cut : ((forwardRays A c).filter (fun a => raySlope c p<raySlope c a))=∅ := card_eq_zero.mp idx
    have vp : raySlope c v≤raySlope c p := le_of_not_gt (fun bad => by
      have f : v∈(forwardRays A c).filter (fun a=>raySlope c p<raySlope c a) := mem_filter.mpr ⟨vR,bad⟩
      rw [cut] at f
      exact notMem_empty v f)
    have pos : 0<planarOrientation c v u := by
      rw [orientation_eq_slope_difference vr.ne ul.ne.symm]
      exact mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (sub_pos.mpr vr) (sub_neg.mpr ul))
        (sub_neg.mpr uv)
    apply Set.disjoint_left.mp empty _ pb
    rw [wedge_swap,mem_wedge_iff_sides pos,orientation_eq_slope_difference vr.ne pr.ne,
      orientation_eq_slope_difference pr.ne ul.ne.symm]
    exact ⟨mul_nonneg (mul_nonneg (sub_nonneg.mpr vr.le) (sub_nonneg.mpr pr.le)) (sub_nonneg.mpr vp),
      mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr pr.le)
        (sub_nonpos.mpr ul.le)) (sub_nonpos.mpr (uv.le.trans vp))⟩
  · right
    apply card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr ?_)
    intro p mem
    obtain ⟨pb,idx⟩ := mem_filter.mp mem
    have pr := apart p pb
    have pv := (Finset.card_filter_eq_iff.mp idx) v vR
    have pos : 0<planarOrientation c u v := by
      rw [orientation_eq_slope_difference ul.ne.symm vr.ne]
      exact mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos (sub_neg.mpr ul) (sub_pos.mpr vr))
        (sub_neg.mpr vu)
    apply Set.disjoint_left.mp empty _ pb
    rw [mem_wedge_iff_sides pos,orientation_eq_slope_difference ul.ne.symm pr.ne,
      orientation_eq_slope_difference pr.ne vr.ne]
    exact ⟨mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ul.le)
      (sub_nonneg.mpr pr.le)) (sub_nonpos.mpr (pv.le.trans vu.le)),
      mul_nonneg (mul_nonneg (sub_nonneg.mpr pr.le) (sub_nonneg.mpr vr.le)) (sub_nonneg.mpr pv.le)⟩

/-- The leftmost point of a separated configuration is an outer left
vertex. An interior center therefore leaves at least one backward ray. -/
theorem exists_backward_outer {A B : Finset (Space 2)} {c : Space 2}
    (ca : c∈A) (inner : c∉(convexHull ℝ (A:Set _)).extremePoints ℝ)
    (sep : ∀a∈A,∀b∈B,a 0<b 0) (inj : Set.InjOn (fun x : Space 2=>x 0) (A:Set _)) :
    ∃u∈outerIn A B,u 0<c 0 := by
  obtain ⟨u,ua,least⟩ := exists_min_image A (fun x : Space 2=>x 0) ⟨c,ca⟩
  let f := -(EuclideanSpace.proj (𝕜:=ℝ) (ι:=Fin 2) 0).toLinearMap
  have strict {p : Space 2} (pa : p∈A) (diff : p≠u) : u 0<p 0 :=
    lt_of_le_of_ne (least p pa) (fun e=>diff (inj pa ua e.symm))
  have extA := vertex_of_strict_max A f.toAffineMap ua (fun p pa diff=>
    show -(p 0)< -(u 0) from neg_lt_neg (strict pa diff))
  have ext := vertex_of_strict_max (A∪B) f.toAffineMap (mem_union_left _ ua) (by
    intro p mem diff
    change -(p 0)< -(u 0)
    exact neg_lt_neg ((mem_union.mp mem).elim (fun pa=>strict pa diff) (fun pb=>sep u ua p pb)))
  exact ⟨u,mem_filter.mpr ⟨ua,ext⟩,strict ca (fun eq=>inner (eq ▸ extA))⟩

/-- The endpoint alternative used in the last paragraph of Proposition 21.
When both outer vertices are behind the center there are fewer active
sectors. If one is ahead, the sector between the two extremes is empty. -/
theorem two_outer_end {A B : Finset (Space 2)} {c : Space 2}
    (gp : GeneralPosition (A∪B)) (ca : c∈A) (inner : c∉(convexHull ℝ (A:Set _)).extremePoints ℝ)
    (sep : ∀a∈A,∀b∈B,a 0<b 0) (inj : Set.InjOn (fun x : Space 2=>x 0) (A:Set _))
    (two : (outerIn A B).card=2) :
    (forwardRays A c).card+1<A.card ∧
    ((forwardRays A c).card+2<A.card ∨ (wedgeOccupants A B c 0).card=0 ∨
      (wedgeOccupants A B c (forwardRays A c).card).card=0) := by
  obtain ⟨u,ou,ul⟩ := exists_backward_outer ca inner sep inj
  have ua := (mem_filter.mp ou).1
  let R := forwardRays A c
  have rest : (outerIn A B).erase u |>.Nonempty := by
    apply card_pos.mp
    rw [card_erase_of_mem ou,two]
    decide
  obtain ⟨v,vrest⟩ := rest
  obtain ⟨vu,ov⟩ := mem_erase.mp vrest
  have va := (mem_filter.mp ov).1
  have pair : ({u,v} : Finset _) = outerIn A B := eq_of_subset_of_card_le
    (insert_subset ou (singleton_subset_iff.mpr ov)) (by simp [two,vu.symm])
  have uc : u≠c := fun e=>ul.ne (congrArg (fun p : Space 2=>p 0) e)
  have vc : v≠c := by
    rintro rfl
    exact inner ((inter_extremePoints_subset_extremePoints_of_subset
      (convexHull_mono (𝕜:=ℝ) (coe_subset.mpr (subset_union_left (s₁:=A) (s₂:=B)))))
      ⟨subset_convexHull ℝ _ ca,(mem_filter.mp ov).2⟩)
  have rA : R⊆A := filter_subset ..
  have cR : c∉R := fun m=>(lt_irrefl _) (mem_filter.mp m).2
  have uR : u∉R := fun m=>ul.not_gt (mem_filter.mp m).2
  have card₀ : (insert c (insert u R)).card=R.card+2 := by simp [cR,uR,uc.symm]
  have sub : insert c (insert u R)⊆A := insert_subset ca (insert_subset ua rA)
  have count := card_le_card sub
  rw [card₀] at count
  refine ⟨by change R.card+1<A.card; omega,?_⟩
  rcases lt_or_gt_of_ne (fun eq=>vc (inj va ca eq)) with vl|vr
  · left
    have out : v∉insert c (insert u R) := by
      simp only [mem_insert,not_or]
      exact ⟨vc,vu,fun m=>vl.not_gt (mem_filter.mp m).2⟩
    have many := card_le_card (insert_subset va sub)
    rw [card_insert_of_notMem out,card₀] at many
    change R.card+2<A.card
    omega
  · right
    let f := (EuclideanSpace.proj (𝕜:=ℝ) (ι:=Fin 2) 0).toLinearMap.toAffineMap
    have empty := critical_edge_wedge gp f sep ua va ca vu.symm uc vc (mem_filter.mp ou).2
      (mem_filter.mp ov).2 (fun x xa ext=>by
        have m : x∈outerIn A B := mem_filter.mpr ⟨xa,ext⟩
        simpa [←pair] using m)
    exact mixed_outer_end ul vr va (sep c ca) (raySlope_ne
      (generalPosition_subset gp subset_union_left) ca ua va ul.ne.symm vr.ne vu.symm) empty

end
end ConvexHoles
