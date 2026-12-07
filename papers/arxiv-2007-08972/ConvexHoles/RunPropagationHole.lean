import ConvexHoles.AdjacentIndexSectors
import ConvexHoles.HoleExtension

namespace ConvexHoles.ForwardOrder
open Finset Set
open scoped Classical
noncomputable section

/-- The slope rank decreases when the slope increases, including when an
endpoint is itself a left ray. -/
private theorem rank_anti {A : Finset (Space 2)} {c x y : Space 2} (h : raySlope c x≤raySlope c y) :
    wedgeIndex A c y≤wedgeIndex A c x :=
  card_le_card (fun a ha=>mem_filter.mpr ⟨(mem_filter.mp ha).1,h.trans_lt (mem_filter.mp ha).2⟩)

/-- The local four vertices remain a true divided hole if the five
trial points are convex. They occupy only the two immediately adjacent
sectors. The only possible fifth point in that window is p itself in
the first double sector, which is outside their hull by convexity. -/
theorem run_trial_not_convex {A B : Finset (Space 2)} {c : Space 2} (F : ForwardOrder A c)
    (gp : GeneralPosition (A∪B)) (sep : ∀a∈A,∀b∈B,a 0<b 0) (ca : c∈A)
    (no : ¬(dividedHoles A B).Nonempty) {m u : Fin (forwardRays A c).card} (next : u.val=m.val+1)
    {p t z : Space 2} (pb : p∈B) (tb : t∈B) (zb : z∈B) (pt : p≠t) (pz : p≠z)
    (ti : wedgeIndex A c t=m.val) (zi : wedgeIndex A c z=u.val)
    (previous : ∀x∈wedgeOccupants A B c m.val,x=t ∨ x=p)
    (current : ∀x∈wedgeOccupants A B c u.val,x=z) :
    ¬ConvexPosition ({p,t,F.ray m,F.ray u,z}:Finset _) := by
  intro cv
  let Q : Finset (Space 2) := {t,F.ray m,F.ray u,z}
  have member (x : Space 2) : x∈Q ↔ x=t ∨ x=F.ray m ∨ x=F.ray u ∨ x=z := by simp [Q]
  have e : insert p Q={p,t,F.ray m,F.ray u,z} := rfl
  have monotone : Q⊆insert p Q := subset_insert ..
  have qcv : ConvexPosition Q := fun x hx=>inter_extremePoints_subset_extremePoints_of_subset
    (convexHull_mono (𝕜:=ℝ) (Finset.coe_subset.mpr monotone)) ⟨subset_convexHull ℝ _ hx,cv x (monotone hx)⟩
  have apart {a b : Space 2} (aa : a∈A) (bb : b∈B) : a≠b := fun eq=>(sep _ aa _ bb).ne (congrArg (fun x : Space 2=>x 0) eq)
  have pm := (apart (F.mem_left m) pb).symm
  have pu := (apart (F.mem_left u) pb).symm
  have pn : p∉Q := by simp [Q,pt,pm,pu,pz]
  have pout : p∉convexHull ℝ (Q:Set _) := by
    have hm : p∈insert p Q := mem_insert_self ..
    simpa [erase_insert pn] using (extreme_iff_not_in_erase hm).mp (cv p hm)
  have mu : F.ray m≠F.ray u := by
    intro eq
    have a := F.index_ray m
    rw [eq,F.index_ray] at a
    omega
  have tz : t≠z := by rintro rfl;omega
  have tm := (apart (F.mem_left m) tb).symm
  have tu := (apart (F.mem_left u) tb).symm
  have mz := apart (F.mem_left m) zb
  have uz := apart (F.mem_left u) zb
  have sz : Q.card=4 := by simp [Q,tm,tu,tz,mu,mz,uz]
  have tr := sep c ca t tb
  have zr := sep c ca z zb
  have right (x) (xq : x∈Q) : c 0<x 0 := by
    rcases (member x).mp xq with rfl|rfl|rfl|rfl
    exacts [tr,F.right m,F.right u,zr]
  have slopes (x) (xq : x∈Q) : raySlope c (F.ray u)≤raySlope c x ∧ raySlope c x≤raySlope c t := by
    have low {x : Space 2} (idx : wedgeIndex A c x≤u.val) : raySlope c (F.ray u)≤raySlope c x :=
      le_of_not_gt (fun h=>idx.not_gt ((F.below_iff u x).mp h))
    have top_m : raySlope c (F.ray m)≤raySlope c t := le_of_not_gt (fun h=>by
      have := (F.below_iff m t).mp h
      omega)
    have zlow := low (x:=z) zi.le
    have zhigh := (F.below_iff m z).mpr (show m.val<wedgeIndex A c z by omega)
    have um := F.descending (show m<u by change m.val<u.val;omega)
    rcases (member x).mp xq with rfl|rfl|rfl|rfl
    exacts [⟨low (by omega),le_rfl⟩,⟨um.le,top_m⟩,⟨le_rfl,um.le.trans top_m⟩,⟨zlow,zhigh.le.trans top_m⟩]
  have less : raySlope c (F.ray u)<raySlope c t := by
    have um := F.descending (show m<u by change m.val<u.val;omega)
    exact um.trans_le (slopes (F.ray m) ((member _).mpr (Or.inr (Or.inl rfl)))).2
  have cone : (Q:Set _)⊆planarWedge c (F.ray u) t := fun x hx=>
    (wedge_as_slope_interval (F.right u) tr (right _ hx) less).mpr (slopes _ hx)
  have coneHull := convexHull_min cone (convex_planarWedge c (F.ray u) t)
  let L := (EuclideanSpace.proj (𝕜:=ℝ) (ι:=Fin 2) 0).toLinearMap
  have forward : convexHull ℝ (Q:Set _) ⊆ L ⁻¹' Ioi (c 0) :=
    convexHull_min right ((convex_Ioi _).linear_preimage L)
  have real {x : Space 2} (xv : x∈A∪B) (inside : x∈convexHull ℝ (Q:Set _)) : x∈Q := by
    have xf : c 0<x 0 := forward inside
    have bounds := (wedge_as_slope_interval (F.right u) tr xf less).mp (coneHull inside)
    have b₁ := rank_anti (A:=A) bounds.1
    have b₂ := rank_anti (A:=A) bounds.2
    rw [F.index_ray] at b₁
    rw [ti] at b₂
    have label : wedgeIndex A c x=m.val ∨ wedgeIndex A c x=u.val := by omega
    rcases mem_union.mp xv with xa|xb
    · let j := F.point.symm ⟨x,mem_filter.mpr ⟨xa,xf⟩⟩
      have eq : F.ray j=x := congrArg Subtype.val (F.point.apply_symm_apply _)
      rw [←eq,F.index_ray] at label
      rcases label with h|h
      · have jm : j=m := Fin.ext h
        exact (member _).mpr (Or.inr (Or.inl (eq.symm.trans (congrArg F.ray jm))))
      · have ju : j=u := Fin.ext h
        exact (member _).mpr (Or.inr (Or.inr (Or.inl (eq.symm.trans (congrArg F.ray ju)))))
    · rcases label with h|h
      · rcases previous x (mem_filter.mpr ⟨xb,h⟩) with hit|hit
        · exact (member _).mpr (Or.inl hit)
        · exact (pout (hit ▸ inside)).elim
      · exact (member _).mpr (Or.inr (Or.inr (Or.inr (current x (mem_filter.mpr ⟨xb,h⟩)))))
  have sub : Q⊆A∪B := by
    intro x hx
    rcases (member _).mp hx with rfl|rfl|rfl|rfl
    exacts [mem_union_right _ tb,mem_union_left _ (F.mem_left m),mem_union_left _ (F.mem_left u),mem_union_right _ zb]
  have hole : Q∈holes (A∪B) 4 := mem_holes.mpr ⟨sz,sub,qcv,
    Set.disjoint_left.mpr (fun x hx hi=>extreme_outside_interior (qcv x (real hx (interior_subset hi))) hi)⟩
  have both : (Q∩A).Nonempty ∧ (Q∩B).Nonempty :=
    ⟨⟨F.ray m,mem_inter.mpr ⟨by simp [Q],F.mem_left m⟩⟩,⟨t,mem_inter.mpr ⟨by simp [Q],tb⟩⟩⟩
  exact no (divided_pentagon_of_convex_extension gp hole both (mem_union_right A pb) pn cv)

end
end ConvexHoles.ForwardOrder
