import ConvexHoles.HexagonFlank

namespace ConvexHoles.Hexagon.FiveBlock
open Finset
open scoped Classical
noncomputable section
variable {V U : Finset Pt} {d : Pt} (F : FiveBlock V U d)

def added : Finset Pt := {F.p 0,F.q 0,d,F.q 4,F.p 5}

theorem mem_added {z : Pt} : z∈F.added ↔ z=F.p 0 ∨ z=F.q 0 ∨ z=d ∨ z=F.q 4 ∨ z=F.p 5 := by simp [added]

theorem added_inside : F.added⊆U := by
  intro x xm
  rcases F.mem_added.mp xm with rfl|rfl|rfl|rfl|rfl
  · exact F.boundary_in 0
  · exact (mem_sdiff.mp (F.midpoint_in 0)).1
  · exact (mem_sdiff.mp F.center_in).1
  · exact (mem_sdiff.mp (F.midpoint_in 4)).1
  · exact F.boundary_in 5

theorem added_card : F.added.card=5 := by
  have db (i) : d≠F.p i := fun e => (mem_sdiff.mp F.center_in).2 (e ▸ F.outer i)
  have dq (i) : d≠F.q i := fun e => (mem_sdiff.mp F.dc).2 (e ▸ F.inner i)
  have pq (i j) : F.p i≠F.q j := fun e => (mem_sdiff.mp (F.midpoint_in j)).2 (e ▸ F.outer i)
  have pp : F.p 0≠F.p 5 := F.p.injective.ne (by decide)
  have qq : F.q 0≠F.q 4 := F.q.injective.ne (by decide)
  simp [added,db,dq,pq,Ne.symm (db _),Ne.symm (dq _),Ne.symm (pq _ _),pp,qq]

/-- Figure 7 in Valtr. Replacing the outer points in the five sectors
by the two endpoint pairs and the center produces a convex polygon. -/
theorem replacement_convex {A R : Finset Pt} (positive : F.s=1)
    (central : 0<planarOrientation d (F.q 4) (F.q 0))
    (av : A⊆V) (outer : ConvexPosition A) (ra : R⊆A) (dis : Disjoint R U)
    (hU : (U:Set Pt) ⊆ convexHull ℝ (A:Set Pt)) (absent : ∀x∈R,∀i,¬F.aperture i x) :
    ConvexPosition (R∪F.added) := by
  let u := F.p 0
  let c := F.q 0
  let e := F.q 4
  let v := F.p 5
  let Q := R∪F.added
  have xb {x} (hx : x∈R) : x∉U := Finset.disjoint_left.mp dis hx
  have no {x} (hx : x∈U) (i : Fin 5) : ¬F.aperture i x := by
    intro mem
    have wrong := mem.2.1
    rw [s_swap] at wrong
    linarith [F.base i x hx]
  have lv (x) (xv : x∈V) (pos : x∉U ∨ x=v ∨ x=e) (om : ∀i,¬F.aperture i x) :
      planarOrientation d u x<0 ∧ 0<planarOrientation u c x := by
    simpa [u,c,sArea,positive] using F.flank x xv pos om
  have rv (x) (xv : x∈V) (pos : x∉U ∨ x=u ∨ x=c) (om : ∀i,¬F.aperture i x) :
      0<planarOrientation d v x ∧ 0<planarOrientation e v x := by
    have sides := F.reverse.flank x xv (show x∉U ∨ x=F.reverse.p 5 ∨ x=F.reverse.q 4 from pos)
      (fun i m => om i.rev ((F.reverse_aperture i x).mp m))
    change sArea (-F.s) d v x<0 ∧ 0<sArea (-F.s) v e x at sides
    refine ⟨by simpa [sArea,positive] using sides.1,?_⟩
    have r : 0<sArea F.s e v x := signed_reverse F.s e v x ▸ sides.2
    simpa [sArea,positive] using r
  have uU := F.boundary_in 0
  have vU := F.boundary_in 5
  have cU := (mem_sdiff.mp (F.midpoint_in 0)).1
  have eU := (mem_sdiff.mp (F.midpoint_in 4)).1
  have leftR (x) (hx : x∈R) := lv x (av (ra hx)) (Or.inl (xb hx)) (absent _ hx)
  have rightR (x) (hx : x∈R) := rv x (av (ra hx)) (Or.inl (xb hx)) (absent _ hx)
  have leftV := lv v (F.island.1 vU) (Or.inr (Or.inl rfl)) (no vU)
  have leftE := lv e (F.island.1 eU) (Or.inr (Or.inr rfl)) (no eU)
  have rightU := rv u (F.island.1 uU) (Or.inr (Or.inl rfl)) (no uU)
  have rightC := rv c (F.island.1 cU) (Or.inr (Or.inr rfl)) (no cU)
  have du : 0<planarOrientation d u c := by simpa [positive,sArea,u,c] using (F.triangle_signs 0).1
  have dv : 0<planarOrientation d e v := by
    rw [←orientation_cyclic]; simpa [positive,sArea,e,v] using (F.triangle_signs 4).2.2
  have flip (a b : Pt) : planarOrientation d a b= -planarOrientation d b a := orientation_swap d b a
  have eu : 0<planarOrientation d e u := by rw [flip]; exact neg_pos.mpr leftE.1
  have cone (x) (hx : x∈R) : InCone d e c x := by
    have xu : 0<planarOrientation d x u := by rw [flip]; exact neg_pos.mpr (leftR x hx).1
    have both := signed_between (s:=1) (w:=d) (u:=e) (v:=c) (z:=v) (a:=u) (y:=x)
      (by simpa [sArea] using rightU.1) (by simpa [sArea] using (rightR x hx).1)
      (by simpa [sArea] using xu.le) (by simpa [sArea] using dv)
      (by simpa [sArea] using rightC.1) (by simpa [sArea] using eu) (by simpa [sArea] using du)
    simpa [InCone,sArea] using both
  have left (x) (hx : x∈Q) (xu : x≠u) (xc : x≠c) : 0<planarOrientation u c x := by
    rcases mem_union.mp hx with h|added
    · exact (leftR x h).2
    rcases F.mem_added.mp added with a|b|rfl|rfl|rfl
    · exact (xu a).elim
    · exact (xc b).elim
    · exact orientation_cyclic _ u c ▸ du
    · exact leftE.2
    · exact leftV.2
  have right (x) (hx : x∈Q) (xe : x≠e) (xv : x≠v) : 0<planarOrientation e v x := by
    rcases mem_union.mp hx with h|added
    · exact (rightR x h).2
    rcases F.mem_added.mp added with rfl|rfl|rfl|a|b
    · exact rightU.2
    · exact rightC.2
    · exact orientation_cyclic _ e v ▸ dv
    · exact (xe a).elim
    · exact (xv b).elim
  have hull : convexHull ℝ (Q:Set Pt)⊆convexHull ℝ (A:Set Pt) := by
    apply convexHull_min _ (convex_convexHull ℝ _)
    intro x hx
    exact (mem_union.mp hx).elim (fun h => subset_convexHull ℝ _ (ra h)) (fun h => hU (F.added_inside h))
  have md : d∈Q := mem_union_right _ (F.mem_added.mpr (Or.inr (Or.inr (Or.inl rfl))))
  have centerEx : d∈(convexHull ℝ (Q:Set Pt)).extremePoints ℝ := by
    apply vertex_of_strict_max Q (orientationHeight d c-orientationHeight d e) md
    intro x xm neq
    change orientationHeight d c x-orientationHeight d e x<orientationHeight d c d-orientationHeight d e d
    simp only [orientationHeight_apply,orientation_left,sub_zero]
    rcases mem_union.mp xm with h|added
    · have rr := cone x h; rw [flip] ; linarith [rr.1,rr.2]
    rcases F.mem_added.mp added with rfl|rfl|bad|rfl|rfl
    · rw [flip]; linarith
    · simpa [c,e] using central
    · exact (neq bad).elim
    · rw [flip]; simpa [c,e] using central
    · rw [flip]; linarith [rightC.1]
  have uc : u≠c := by
    intro eq
    exact (mem_sdiff.mp (F.midpoint_in 0)).2 (show c∈layer U from eq ▸ (show u∈layer U from F.outer 0))
  have ev : e≠v := by
    intro eq
    exact (mem_sdiff.mp (F.midpoint_in 4)).2 (show e∈layer U from eq.symm ▸ (show v∈layer U from F.outer 5))
  intro x xm
  rcases mem_union.mp xm with h|added
  · exact inter_extremePoints_subset_extremePoints_of_subset hull ⟨subset_convexHull ℝ _ (mem_union_left _ h),outer x (ra h)⟩
  have xQ : x∈Q := mem_union_right _ added
  rcases F.mem_added.mp added with rfl|rfl|rfl|rfl|rfl
  · exact edge_vertex xQ uc (orientationHeight u c) (by simp [u,c]) (by simp [u,c]) (fun z h a b => by simpa using left z h a b)
  · exact edge_vertex xQ uc.symm (orientationHeight u c) (by simp [u,c]) (by simp [u,c]) (fun z h a b => by simpa using left z h b a)
  · exact centerEx
  · exact edge_vertex xQ ev (orientationHeight e v) (by simp [e,v]) (by simp [e,v]) (fun z h a b => by simpa using right z h a b)
  · exact edge_vertex xQ ev.symm (orientationHeight e v) (by simp [e,v]) (by simp [e,v]) (fun z h a b => by simpa using right z h b a)

end
end ConvexHoles.Hexagon.FiveBlock
