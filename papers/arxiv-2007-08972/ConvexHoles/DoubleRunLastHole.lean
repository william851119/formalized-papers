import ConvexHoles.RunPropagationHole
import ConvexHoles.DoubleRunFarPair

namespace ConvexHoles.ForwardOrder
open Finset Set
open scoped Classical
noncomputable section

private theorem anti_rank {A : Finset (Space 2)} {c x y : Space 2} (h : raySlope c x≤raySlope c y) :
    wedgeIndex A c y≤wedgeIndex A c x :=
  card_le_card (fun _ ha=>mem_filter.mpr ⟨(mem_filter.mp ha).1,h.trans_lt (mem_filter.mp ha).2⟩)

/-- The last singleton plus the final two right vertices and their shared
left boundary m form a genuine four-hole whenever the trial five are
convex. Only m is an actual left ray between the two bounding right
rays. This also covers a final terminal wedge. -/
theorem last_double_extension {A B : Finset (Space 2)} {c : Space 2} (F : ForwardOrder A c)
    (gp : GeneralPosition (A∪B)) (sep : ∀a∈A,∀b∈B,a 0<b 0) (ca : c∈A)
    {m : Fin (forwardRays A c).card} {p t r s : Space 2} (pb : p∈B) (tb : t∈B) (rb : r∈B) (sb : s∈B)
    (pi : wedgeIndex A c p<m.val) (ti : wedgeIndex A c t=m.val) (ri : wedgeIndex A c r=m.val+1)
    (si : wedgeIndex A c s=m.val+1) (rs : r 0<s 0)
    (single : wedgeOccupants A B c m.val={t}) (double : wedgeOccupants A B c (m.val+1)={r,s})
    (cv : ConvexPosition ({p,t,F.ray m,r,s}:Finset _)) : (dividedHoles A B).Nonempty := by
  let Q : Finset (Space 2) := {t,F.ray m,r,s}
  have memQ (x : Space 2) : x∈Q ↔ x=t ∨ x=F.ray m ∨ x=r ∨ x=s := by simp [Q]
  have ma := F.mem_left m
  have left {b : Space 2} (bb : b∈B) : F.ray m≠b := fun e=>(sep _ ma _ bb).ne (congrArg (fun z : Space 2=>z 0) e)
  have unequal {a b : Space 2} (eq : wedgeIndex A c a≠wedgeIndex A c b) : a≠b := fun h=>eq (congrArg (wedgeIndex A c) h)
  have pn : p∉Q := by
    have pt : p≠t := unequal (by omega)
    have pr : p≠r := unequal (by omega)
    have ps : p≠s := unequal (by omega)
    simp [Q,pt,(left pb).symm,pr,ps]
  have sz : Q.card=4 := by
    have tr : t≠r := unequal (by omega)
    have ts : t≠s := unequal (by omega)
    have rns : r≠s := fun e=>rs.ne (congrArg (fun x : Space 2=>x 0) e)
    simp [Q,(left tb).symm,tr,ts,left rb,left sb,rns]
  have qcv : ConvexPosition Q := fun x hx=>inter_extremePoints_subset_extremePoints_of_subset
    (convexHull_mono (𝕜:=ℝ) (Finset.coe_subset.mpr (subset_insert p Q))) ⟨subset_convexHull ℝ _ hx,cv x (mem_insert_of_mem hx)⟩
  have sub : Q⊆A∪B := by
    intro x xm
    rcases (memQ _).mp xm with rfl|rfl|rfl|rfl
    exacts [mem_union_right _ tb,mem_union_left _ ma,mem_union_right _ rb,mem_union_right _ sb]
  let bottom := if raySlope c r≤raySlope c s then r else s
  have lower : bottom∈B ∧ wedgeIndex A c bottom=m.val+1 ∧ raySlope c bottom≤raySlope c r ∧ raySlope c bottom≤raySlope c s := by
    by_cases ord : raySlope c r≤raySlope c s
    · exact ⟨by simpa [bottom,ord] using rb,by simpa [bottom,ord] using ri,by simp [bottom,ord],by simpa [bottom,ord]⟩
    · exact ⟨by simpa [bottom,ord] using sb,by simpa [bottom,ord] using si,by simpa [bottom,ord] using le_of_not_ge ord,by simp [bottom,ord]⟩
  have above : raySlope c (F.ray m)≤raySlope c t := le_of_not_gt (fun h=>by have := (F.below_iff m t).mp h;omega)
  have low : raySlope c bottom<raySlope c (F.ray m) := (F.below_iff m bottom).mpr (by rw [lower.2.1];omega)
  have lr := sep _ ca _ lower.1
  have tr := sep _ ca _ tb
  have cone : (Q:Set _)⊆planarWedge c bottom t := by
    intro x hx
    have inputs : c 0<x 0 ∧ raySlope c bottom≤raySlope c x ∧ raySlope c x≤raySlope c t := by
      rcases (memQ _).mp hx with eq|eq|eq|eq <;> rw [eq]
      · exact ⟨tr,(low.trans_le above).le,le_rfl⟩
      · exact ⟨F.right m,low.le,above⟩
      · exact ⟨sep _ ca _ rb,lower.2.2.1,((F.below_iff m r).mpr (by omega)).le.trans above⟩
      · exact ⟨sep _ ca _ sb,lower.2.2.2,((F.below_iff m s).mpr (by omega)).le.trans above⟩
    exact (wedge_as_slope_interval lr tr inputs.1 (low.trans_le above)).mpr inputs.2
  have cOut : c∉convexHull ℝ (Q:Set _) := by
    let L := (EuclideanSpace.proj (𝕜:=ℝ) (ι:=Fin 2) 0).toLinearMap
    have incl : convexHull ℝ (Q:Set _)⊆L ⁻¹' Ioi (c 0) := by
      apply convexHull_min _ ((convex_Ioi _).linear_preimage L)
      intro x hx
      rcases (memQ _).mp hx with rfl|rfl|rfl|rfl
      exacts [tr,F.right m,sep _ ca _ rb,sep _ ca _ sb]
    exact fun h=>(lt_irrefl (c 0)) (incl h)
  have known {x : Space 2} (xv : x∈A∪B) (inh : x∈convexHull ℝ (Q:Set _)) : x∈Q := by
    have xw := convexHull_min cone (convex_planarWedge c bottom t) inh
    have xf : c 0<x 0 := (critical_wedge_forward (LinearEquiv.refl ℝ (Space 2)) lr tr xw).resolve_left (fun h=>cOut (h ▸ inh))
    obtain ⟨l,h⟩ := (wedge_as_slope_interval lr tr xf (low.trans_le above)).mp xw
    have upper := anti_rank (A:=A) l
    have lowbound := anti_rank (A:=A) h
    rw [lower.2.1] at upper
    rw [ti] at lowbound
    rcases mem_union.mp xv with xa|xb
    · let j := F.point.symm ⟨x,mem_filter.mpr ⟨xa,xf⟩⟩
      have eq : F.ray j=x := congrArg Subtype.val (F.point.apply_symm_apply _)
      have off := raySlope_ne gp (mem_union_left B ca) (mem_union_right A lower.1) (mem_union_left B xa)
        lr.ne xf.ne (fun e=>(sep x xa _ lower.1).ne (congrArg (fun z : Space 2=>z 0) e.symm))
      have strict : j.val<wedgeIndex A c bottom := (F.below_iff j bottom).mp (eq ▸ l.lt_of_ne off)
      rw [←eq,F.index_ray] at lowbound
      rw [lower.2.1] at strict
      have jm : j=m := Fin.ext (by omega)
      exact (memQ _).mpr (Or.inr (Or.inl (eq.symm.trans (congrArg F.ray jm))))
    · rcases show wedgeIndex A c x=m.val ∨ wedgeIndex A c x=m.val+1 by omega with first|last
      · have singleMem : x∈wedgeOccupants A B c m.val := mem_filter.mpr ⟨xb,first⟩
        rw [single] at singleMem
        exact (memQ _).mpr (Or.inl (Finset.mem_singleton.mp singleMem))
      · have doubleMem : x∈wedgeOccupants A B c (m.val+1) := mem_filter.mpr ⟨xb,last⟩
        rw [double] at doubleMem
        exact (memQ _).mpr (Or.inr (Or.inr (by simpa using doubleMem)))
  have hole : Q∈holes (A∪B) 4 := mem_holes.mpr ⟨sz,sub,qcv,
    Set.disjoint_left.mpr (fun x hx hi=>extreme_outside_interior (qcv x (known hx (interior_subset hi))) hi)⟩
  have both : (Q∩A).Nonempty ∧ (Q∩B).Nonempty :=
    ⟨⟨F.ray m,mem_inter.mpr ⟨by simp [Q],ma⟩⟩,⟨t,mem_inter.mpr ⟨by simp [Q],tb⟩⟩⟩
  exact divided_pentagon_of_convex_extension gp hole both (mem_union_right A pb) pn cv

end
end ConvexHoles.ForwardOrder
