import ConvexHoles.UpperWedgeWindow
import ConvexHoles.ForwardWedgeBlock

namespace ConvexHoles.ForwardOrder
open Finset
open scoped Classical
noncomputable section
variable {A B : Finset (Space 2)} {c : Space 2} (F : ForwardOrder A c)

/-- The backward boundary above the topmost forward ray. -/
theorem upper_boundary (gp : GeneralPosition A) (ca : c∈A)
    (inner : c∉(convexHull ℝ (A:Set _)).extremePoints ℝ)
    (clear : ∀a∈A,a≠c → a 0≠c 0) (non : 0<(forwardRays A c).card) :
    ∃u∈A,u 0<c 0 ∧ raySlope c u<raySlope c (F.ray ⟨0,non⟩) ∧
      ∀a∈A,a 0<c 0 → raySlope c u≤raySlope c a := by
  let z : Fin (forwardRays A c).card := ⟨0,non⟩
  have max (a) (ar : a∈forwardRays A c) : raySlope c a≤raySlope c (F.ray z) := by
    let j := F.point.symm ⟨a,ar⟩
    have val : F.ray j=a := congrArg Subtype.val (F.point.apply_symm_apply _)
    rw [←val]
    exact F.descending.antitone (show z≤j from Nat.zero_le _)
  obtain ⟨u,ua,ul,above,ord,_⟩ := upper_wedge_boundary gp ca inner clear (F.point z).property max
  exact ⟨u,ua,ul,above,ord⟩

/-- The vertices on the left of an upper window are exactly the center,
its single backward boundary, and the indicated initial list of forward rays. -/
theorem upper_left_window (gp : GeneralPosition A) (ca : c∈A)
    (clear : ∀a∈A,a≠c → a 0≠c 0) {u : Space 2} (ua : u∈A) (ul : u 0<c 0)
    (minBack : ∀a∈A,a 0<c 0 → raySlope c u≤raySlope c a)
    (h : Fin (forwardRays A c).card) :
    A.filter (·∈upperWindow c u (F.ray h))=insert c (insert u
      ((Iic h).map (F.point.toEmbedding.trans (Function.Embedding.subtype _)))) := by
  let v := F.ray h
  have vr : c 0<v 0 := F.right h
  have uv : u≠v := fun eq=>(ul.trans vr).ne (congrArg (fun x : Space 2=>x 0) eq)
  have diff := raySlope_ne gp ca ua (F.mem_left h) ul.ne.symm vr.ne uv
  have cc : c∈upperWindow c u v := by
    unfold upperWindow
    split_ifs
    · exact (wedge_vertices ..).1
    · obtain ⟨K⟩ := reflex_coordinates gp ca ua (F.mem_left h)
        (fun eq=>ul.ne (congrArg (fun x : Space 2=>x 0) eq.symm))
        (fun eq=>vr.ne (congrArg (fun x : Space 2=>x 0) eq)) uv
      exact (K.wide c).mpr (.inl K.αc.le)
  ext x
  constructor
  · intro mem
    obtain ⟨xa,xw⟩ := mem_filter.mp mem
    by_cases xc : x=c
    · exact mem_insert.mpr (.inl xc)
    apply mem_insert_of_mem
    rcases lt_or_gt_of_ne (clear x xa xc) with xl|xr
    · have eq := ((upperWindow_backward ul vr xl diff).mp xw).antisymm (minBack x xa xl)
      exact mem_insert.mpr (.inl (not_ne_iff.mp (fun ne=>raySlope_ne gp ca xa ua xl.ne.symm ul.ne.symm ne eq)))
    · let j := F.point.symm ⟨x,mem_filter.mpr ⟨xa,xr⟩⟩
      have val : F.ray j=x := congrArg Subtype.val (F.point.apply_symm_apply _)
      have ranks := (upperWindow_forward ul vr xr diff).mp xw
      rw [←val] at ranks
      exact mem_insert_of_mem (mem_map.mpr ⟨j,mem_Iic.mpr (F.descending.le_iff_ge.mp ranks),val⟩)
  · intro mem
    rcases mem_insert.mp mem with eq|others
    · rw [eq]
      exact mem_filter.mpr ⟨ca,cc⟩
    rcases mem_insert.mp others with eq|mapped
    · rw [eq]
      exact mem_filter.mpr ⟨ua,(upperWindow_backward ul vr ul diff).mpr le_rfl⟩
    obtain ⟨j,jh,rfl⟩ := mem_map.mp mapped
    exact mem_filter.mpr ⟨F.mem_left j,(upperWindow_forward ul vr (F.right j) diff).mpr
      (F.descending.antitone (mem_Iic.mp jh))⟩

theorem upper_left_card (gp : GeneralPosition A) (ca : c∈A)
    (clear : ∀a∈A,a≠c → a 0≠c 0) {u : Space 2} (ua : u∈A) (ul : u 0<c 0)
    (minBack : ∀a∈A,a 0<c 0 → raySlope c u≤raySlope c a) (h : Fin (forwardRays A c).card) :
    (A.filter (·∈upperWindow c u (F.ray h))).card=h.val+3 := by
  have forward (j : Fin (forwardRays A c).card) := F.right j
  rw [F.upper_left_window gp ca clear ua ul minBack h]
  let E := F.point.toEmbedding.trans (Function.Embedding.subtype _)
  have away {x : Space 2} (le : x 0≤c 0) : x∉(Iic h).map E := by
    rintro mem
    obtain ⟨j,_,e⟩ := mem_map.mp mem
    change F.ray j=x at e
    exact (forward j).not_ge (by simpa only [e] using le)
  have cn : c∉insert u ((Iic h).map E) := fun mem=>(mem_insert.mp mem).elim
    (fun eq=>ul.ne (congrArg (fun x : Space 2=>x 0) eq.symm)) (away le_rfl)
  rw [card_insert_of_notMem cn,card_insert_of_notMem (away ul.le),card_map,Fin.card_Iic]

/-- Cutting the forward directions at the h-th ray includes precisely
the first h+1 wedge-index fibers of B. -/
theorem upper_right_window (gp : GeneralPosition A) (ca : c∈A) (sep : ∀b∈B,c 0<b 0)
    {u : Space 2} (ua : u∈A) (ul : u 0<c 0) (h : Fin (forwardRays A c).card) :
    B.filter (·∈upperWindow c u (F.ray h))=B.filter (fun b=>wedgeIndex A c b≤h.val) := by
  have rv := F.right h
  have uv : u≠F.ray h := fun eq=>(ul.trans rv).ne (congrArg (fun x : Space 2=>x 0) eq)
  have diff := raySlope_ne gp ca ua (F.mem_left h) ul.ne.symm rv.ne uv
  apply filter_congr
  intro b bb
  rw [upperWindow_forward ul rv (sep b bb) diff]
  simpa only [not_lt] using not_congr (F.below_iff h b)

theorem upper_right_card (gp : GeneralPosition A) (ca : c∈A) (sep : ∀b∈B,c 0<b 0)
    {u : Space 2} (ua : u∈A) (ul : u 0<c 0) (h : Fin (forwardRays A c).card) :
    (B.filter (·∈upperWindow c u (F.ray h))).card=
      ∑j∈range (h.val+1),(wedgeOccupants A B c j).card := by
  rw [F.upper_right_window gp ca sep ua ul h]
  let D := B.filter (fun b=>wedgeIndex A c b≤h.val)
  calc D.card=∑j∈range (h.val+1),(D.filter (fun b=>wedgeIndex A c b=j)).card := by
          apply card_eq_sum_card_fiberwise
          intro b hb
          exact mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hb).2)
       _=_ := by
          apply sum_congr rfl
          intro j jh
          congr 1
          ext b
          simp only [D,wedgeOccupants,mem_filter]
          have jle : j≤h.val := Nat.le_of_lt_succ (mem_range.mp jh)
          exact ⟨fun m=>⟨m.1.1,m.2⟩,fun ⟨bb,eq⟩=>⟨⟨bb,eq ▸ jle⟩,eq⟩⟩

end
end ConvexHoles.ForwardOrder
