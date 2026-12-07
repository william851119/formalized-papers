import ConvexHoles.DoubleRunLastHole
import ConvexHoles.DoubleRunInduction

namespace ConvexHoles.ForwardOrder
open Finset
open scoped Classical
noncomputable section

/-- The final comparison of the extreme members of the two double
sectors, in the orientation where the last contains the farther point. -/
theorem increasing_double_run {A B : Finset (Space 2)} {c : Space 2} (F : ForwardOrder A c)
    (gp : GeneralPosition (A∪B)) (sep : ∀a∈A,∀b∈B,a 0<b 0) (no : ¬(dividedHoles A B).Nonempty)
    (xinj : Set.InjOn (fun p : Space 2=>p 0) (A∪B:Finset _)) (ca : c∈A)
    (inner : c∉(convexHull ℝ (A:Set _)).extremePoints ℝ)
    (outer : ∀a∈A,c 0<a 0 → a∈(convexHull ℝ (A:Set _)).extremePoints ℝ)
    {i j : ℕ} (span : i+1<j) (fit : j≤(forwardRays A c).card) (six : 6≤B.card)
    {p q r s : Space 2} (b : ℕ → Space 2)
    (first : wedgeOccupants A B c i={p,q}) (qleft : q 0<p 0)
    (single : ∀k,i<k → k<j → wedgeOccupants A B c k={b k})
    (last : wedgeOccupants A B c j={r,s}) (rleft : r 0<s 0) (far : p 0<s 0)
    (initial : 0<planarOrientation p q (b (i+1))) : False := by
  let m : Fin (forwardRays A c).card := ⟨j-1,by omega⟩
  let t := b (j-1)
  have jpos : 0<j := by omega
  have endIndex : m.val+1=j := by change j-1+1=j; omega
  have cr : r≠s := fun e=>rleft.ne (congrArg (fun x : Space 2=>x 0) e)
  have lastSize : (wedgeOccupants A B c j).card=2 := by rw [last];simp [cr]
  have proof := F.double_run_induction gp sep no xinj ca inner outer span fit six b first qleft single lastSize initial
    (j-1) (by omega) (by omega)
  have above : 0<planarOrientation (F.ray m) p t := proof.side
  have tp : t 0<p 0 := proof.left
  have pm : p∈wedgeOccupants A B c i := by simp [first]
  have rm : r∈wedgeOccupants A B c j := by simp [last]
  have sm : s∈wedgeOccupants A B c j := by simp [last]
  have tm : t∈wedgeOccupants A B c m.val := by
    change b (j-1)∈wedgeOccupants A B c (j-1)
    rw [single _ (by omega) (by omega)];exact mem_singleton_self _
  obtain ⟨pb,pi⟩ := mem_filter.mp pm
  obtain ⟨rb,ri⟩ := mem_filter.mp rm
  obtain ⟨sb,si⟩ := mem_filter.mp sm
  obtain ⟨tb,ti⟩ := mem_filter.mp tm
  have clear (x) (xa : x∈A) (ne : x≠c) : x 0≠c 0 := fun e=>ne (xinj (mem_union_left B xa) (mem_union_left B ca) e)
  obtain ⟨d,_,window,_⟩ := F.adjacent_primitives gp ca sep inner clear m
  have rd : r∈B.filter (·∈planarWedge c d (F.ray m)) := by
    rw [←window.right,endIndex]
    exact rm
  have sd : s∈B.filter (·∈planarWedge c d (F.ray m)) := by
    rw [←window.right,endIndex]
    exact sm
  let L := (EuclideanSpace.proj (𝕜:=ℝ) (ι:=Fin 2) 0).toLinearMap.toAffineMap
  have earliest (z) (zb : z∈B) (zw : z∈planarWedge c d (F.ray m)) : r 0≤z 0 := by
    have mem : z∈B.filter (·∈planarWedge c d (F.ray m)) := mem_filter.mpr ⟨zb,zw⟩
    rw [←window.right,endIndex,last] at mem
    rcases Finset.mem_insert.mp mem with e|h
    exacts [e ▸ le_rfl,(Finset.mem_singleton.mp h) ▸ rleft.le]
  have comparison := wedge_triangle_of_no_pentagon gp no L sep ca window.first window.last rb sb
    window.positive window.clean (mem_filter.mp rd).2 (mem_filter.mp sd).2 earliest rleft
  have below : 0<planarOrientation (F.ray m) r s := by
    rw [←orientation_cyclic s (F.ray m) r]
    exact comparison.2.2.1
  have lt : i<m.val := by change i<j-1;omega
  have spt : raySlope c t<raySlope c p := by
    by_contra! bad
    have rank : wedgeIndex A c t≤wedgeIndex A c p :=
      card_le_card (fun _ mem=>mem_filter.mpr ⟨(mem_filter.mp mem).1,bad.trans_lt (mem_filter.mp mem).2⟩)
    omega
  have sht : raySlope c (F.ray m)<raySlope c t := by
    have ne := raySlope_ne gp (mem_union_left B ca) (mem_union_left B (F.mem_left m)) (mem_union_right A tb)
      (F.right m).ne (sep _ ca _ tb).ne (fun e=>(sep _ (F.mem_left m) _ tb).ne (congrArg (fun x : Space 2=>x 0) e))
    exact (le_of_not_gt (fun h=>by have := (F.below_iff m t).mp h;omega)).lt_of_ne ne
  have shr := (F.below_iff m r).mpr (show m.val<wedgeIndex A c r by omega)
  have shs := (F.below_iff m s).mpr (show m.val<wedgeIndex A c s by omega)
  have ma := F.mem_left m
  have orient {a z : Space 2} (ar : c 0<a 0) (zr : c 0<z 0) (h : raySlope c a<raySlope c z) :
      0<planarOrientation c a z := (orientation_pos_iff_slope_lt ar zr).mpr h
  have pr := sep c ca p pb
  have tr := sep c ca t tb
  have rr := sep c ca r rb
  have sr := sep c ca s sb
  have mp := sht.trans spt
  have pentagon := double_run_far_pair_convex (F.right m) (sep _ ma t tb) (sep _ ma r rb) (sep _ ma s sb)
    tp far rleft (orient tr pr spt) (orient (F.right m) tr sht) (orient (F.right m) pr mp)
    (orient rr (F.right m) shr) (orient sr (F.right m) shs) (orient rr pr (shr.trans mp))
    (orient sr pr (shs.trans mp)) above below
  exact no (F.last_double_extension gp sep ca pb tb rb sb (by omega) ti (ri.trans endIndex.symm) (si.trans endIndex.symm)
    rleft (single _ lt (by omega)) (endIndex ▸ last) pentagon)

end
end ConvexHoles.ForwardOrder
