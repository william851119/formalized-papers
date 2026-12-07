import ConvexHoles.HexagonFiveBlock

namespace ConvexHoles.Hexagon.FiveBlock
open Finset
open scoped Classical
noncomputable section
variable {V U : Finset Pt} {d : Pt} (F : FiveBlock V U d)
include F

theorem center_in : d∈core U := (mem_sdiff.mp F.dc).1
theorem midpoint_in (i) : F.q i∈core U := (mem_filter.mp (F.inner i)).1
theorem boundary_in (i) : F.p i∈U := (mem_filter.mp (F.outer i)).1
theorem sign_ne : F.s≠0 := F.sign.elim (fun e => e ▸ one_ne_zero) (fun e => e ▸ neg_ne_zero.mpr one_ne_zero)

private theorem s_hull {a b x : Pt} {A : Set Pt} (inside : x∈convexHull ℝ A)
    (lower : ∀p∈A,0≤sArea F.s a b p) : 0≤sArea F.s a b x := by
  let L := F.s • orientationHeight a b
  have val (y) : L y=sArea F.s a b y := by change F.s*orientationHeight a b y=_; simp [sArea]
  apply val x ▸ (show 0≤L x from convexHull_min (t:=L ⁻¹' Set.Ici 0) _ ((convex_Ici _).affine_preimage L) inside)
  intro z hz; change 0≤L z; rw [val]; exact lower z hz

private theorem area_nonzero {a b x : Pt} (aU : a∈U) (bU : b∈U) (xv : x∈V)
    (ab : a≠b) (ax : a≠x) (bx : b≠x) : sArea F.s a b x≠0 :=
  mul_ne_zero F.sign_ne (orientation_nonzero F.gp (F.island.1 aU) (F.island.1 bU) xv ab ax bx)

private theorem cone_implies_aperture (i : Fin 5) {x : Pt} (xv : x∈V) (outside : x∉U)
    (u : 0<sArea F.s d (F.p i.castSucc) x) (v : 0<sArea F.s d x (F.p i.succ)) : F.aperture i x := by
  let a := F.p i.castSucc
  let b := F.p i.succ
  let w := F.q i
  have wu := (mem_sdiff.mp (F.midpoint_in i)).1
  have un (j) : F.p j≠F.q i := fun e => (mem_sdiff.mp (F.midpoint_in i)).2 (e ▸ F.outer j)
  have area := (s_cycle F.s d a b).symm ▸ F.strict_base i F.center_in
  have back : sArea F.s a b x<0 := by
    by_contra! positive
    apply outside (F.island.2 x xv _)
    have tri := (signed_triangle F.sign area).mpr ⟨u.le,positive,(s_cycle F.s b d x).symm ▸ v.le⟩
    apply convexHull_mono _ tri
    rintro y (rfl|rfl|eq)
    · exact (mem_sdiff.mp F.center_in).1
    · exact F.boundary_in _
    · exact (Set.mem_singleton_iff.mp eq) ▸ F.boundary_in _
  have front : 0<sArea F.s b a x := by rw [s_swap]; exact neg_pos.mpr back
  have one : 0≤sArea F.s x b w := by
    apply F.s_hull (F.tri i)
    rintro y (rfl|rfl|eq)
    · rw [←s_cycle]; exact v.le
    · rw [s_cycle]; exact front.le
    · simp [Set.mem_singleton_iff.mp eq,b,sArea]
  have three : 0≤sArea F.s a x w := by
    apply F.s_hull (F.tri i)
    rintro y (rfl|rfl|eq)
    · rw [←s_cycle]; exact u.le
    · simp [a,sArea]
    · rw [Set.mem_singleton_iff.mp eq,←s_cycle]; exact front.le
  have bx (j) : F.p j≠x := fun e => outside (e ▸ F.boundary_in j)
  have wx : w≠x := fun e => outside (e ▸ wu)
  exact ⟨lt_of_le_of_ne ((s_cycle F.s x b w) ▸ one) (F.area_nonzero (F.boundary_in _) wu xv (un _) (bx _) wx).symm,
    front,lt_of_le_of_ne ((s_cycle F.s w a x).symm ▸ three) (F.area_nonzero wu (F.boundary_in _) xv (un _).symm wx (bx _)).symm⟩

omit F in
private theorem reverse_triangle (a b d : Pt) : ({b,a,d}:Set Pt)={d,a,b} := by
  ext x
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
  tauto

/-- For a point retained in the trial polygon, the initial ray and the
first cap edge are supporting lines on the required sides. The same
calculation applies to the far boundary vertex and the far apex. -/
theorem flank (x : Pt) (xv : x∈V) (position : x∉U ∨ x=F.p 5 ∨ x=F.q 4)
    (omitted : ∀i,¬F.aperture i x) :
    sArea F.s d (F.p 0) x<0 ∧ 0<sArea F.s (F.p 0) (F.q 0) x := by
  have du := (mem_sdiff.mp F.center_in).1
  have db (j) : d≠F.p j := fun e => (mem_sdiff.mp F.center_in).2 (e ▸ F.outer j)
  have dq (j) : d≠F.q j := fun e => (mem_sdiff.mp F.dc).2 (e ▸ F.inner j)
  have pq (j i) : F.p j≠F.q i := fun e => (mem_sdiff.mp (F.midpoint_in i)).2 (e ▸ F.outer j)
  have dx : d≠x := by
    rcases position with out|rfl|rfl
    · exact fun e => out (e ▸ du)
    · exact db _
    · exact dq _
  have px (i : Fin 5) : F.p i.castSucc≠x := by
    rcases position with out|rfl|rfl
    · exact fun e => out (e ▸ F.boundary_in _)
    · exact F.p.injective.ne (by have := i.isLt; exact Fin.ne_of_val_ne (by change i.val≠5; omega))
    · exact pq _ _
  have miss (i : Fin 5) (diff : F.q i≠x) : ¬(0<sArea F.s d (F.p i.castSucc) x ∧ sArea F.s d (F.p i.succ) x<0) := by
    rintro ⟨a,b⟩
    have pos : 0<sArea F.s d x (F.p i.succ) := by rw [s_cycle,s_swap,←s_cycle]; exact neg_pos.mpr b
    rcases position with out|p|q
    · exact omitted i (F.cone_implies_aperture i xv out a pos)
    · subst x
      have side := F.base i (F.p 5) (F.boundary_in _)
      have area := (s_cycle F.s d _ _).symm ▸ F.strict_base i F.center_in
      have inside := (signed_triangle F.sign area).mpr ⟨a.le,side,(s_cycle F.s (F.p i.succ) d _).symm ▸ pos.le⟩
      have dh : d∈convexHull ℝ (↑(layer U):Set Pt) := by rw [layer_hull]; exact subset_convexHull ℝ _ du
      apply extreme_outside_triangle (layer_convex U) (F.outer 5) dh (F.outer _) (F.outer _) (db _).symm _ (px _).symm inside
      intro eq; rw [eq] at b; simp [sArea] at b
    · subst x
      have area := (s_cycle F.s d _ _).symm ▸ F.strict_base i F.center_in
      have inside := (signed_triangle F.sign area).mpr ⟨a.le,(F.base i _ (mem_sdiff.mp (F.midpoint_in 4)).1),
        (s_cycle F.s (F.p i.succ) d _).symm ▸ pos.le⟩
      exact F.unique i 4 (fun e => diff (congrArg F.q e)) inside
  have qU (i) := (mem_sdiff.mp (F.midpoint_in i)).1
  let Q := univ.image F.q
  have sub : Q⊆V := by rintro z hz; obtain ⟨i,_,rfl⟩ := mem_image.mp hz; exact F.island.1 (qU i)
  have outQ : d∉Q := by rintro hz; obtain ⟨i,_,e⟩ := mem_image.mp hz; exact dq i e.symm
  have both := hull_straddles F.gp sub (F.island.1 du) xv dx outQ (by simpa [Q] using F.center)
  have mixed : ∃i,sArea F.s d (F.q i) x<0 := by
    rcases F.sign with s|s
    · obtain ⟨z,zm,neg⟩ := both.1
      obtain ⟨i,_,rfl⟩ := mem_image.mp zm
      exact ⟨i,by simpa [sArea,s] using neg⟩
    · obtain ⟨z,zm,pos⟩ := both.2
      obtain ⟨i,_,rfl⟩ := mem_image.mp zm
      exact ⟨i,by simpa [sArea,s] using pos⟩
  have qx (i : Fin 4) : F.q i.castSucc≠x := by
    rcases position with out|rfl|rfl
    · exact fun e => out (e ▸ qU _)
    · exact (pq _ _).symm
    · exact F.q.injective.ne (Fin.ne_of_val_ne (by change i.val≠4; omega))
  have rad := first_side F.p F.q F.tri mixed (fun i => F.area_nonzero du (F.boundary_in _) xv (db _) dx (px i))
    (fun i => miss _ (qx i)) (or_iff_not_imp_right.mpr (fun ne => miss 4 ne))
  refine ⟨rad,?_⟩
  have nz := F.area_nonzero (F.boundary_in 0) (qU 0) xv (pq 0 0) (px 0) (qx 0)
  by_contra! low
  have wrong := lt_of_le_of_ne low nz
  obtain ⟨a,b,c⟩ := F.triangle_signs 0
  have adj := adjacent_sector (s:= -F.s) (d:=d) (a:=F.p 1) (u:=F.p 0) (c:=F.q 0) (x:=x)
    (by rw [signed_reverse]; exact F.strict_base 0 F.center_in)
    (by rw [signed_reverse]; exact b)
    (by rw [signed_reverse]; exact a)
    (by rw [reverse_triangle]; exact F.tri 0)
    (by simpa [sArea] using rad) (by simpa [sArea] using wrong)
  apply omitted 0
  refine ⟨signed_reverse _ _ _ _ ▸ adj.2,signed_reverse _ _ _ _ ▸ adj.1,?_⟩
  rw [s_swap]; exact neg_pos.mpr wrong

end
end ConvexHoles.Hexagon.FiveBlock
