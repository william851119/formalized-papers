import ConvexHoles.RunPropagationGeometry
import ConvexHoles.RunPropagationHole
import ConvexHoles.IndexedDoubleQuad

namespace ConvexHoles.ForwardOrder
open Finset Set
open scoped Classical
noncomputable section

/-- One stage of the geometric induction in Claim 12.4. In the first
stage the two signs come from 12.2–3. Later the preceding strict side
and horizontal inequalities propagate, with the far vertex p in an
earlier sector. -/
theorem run_quad_step {A B : Finset (Space 2)} {c : Space 2} (F : ForwardOrder A c)
    (gp : GeneralPosition (A∪B)) (sep : ∀a∈A,∀b∈B,a 0<b 0) (ca : c∈A)
    (no : ¬(dividedHoles A B).Nonempty) (xinj : Set.InjOn (fun x : Space 2=>x 0) (A∪B:Finset _))
    (outer : ∀a∈A,c 0<a 0 → a∈(convexHull ℝ (A:Set _)).extremePoints ℝ)
    (three : 3≤(forwardRays A c).card) {m u : Fin (forwardRays A c).card} (next : u.val=m.val+1)
    {p t z : Space 2} (pb : p∈B) (tb : t∈B) (zb : z∈B) (tp : t 0<p 0)
    (ti : wedgeIndex A c t=m.val) (zi : wedgeIndex A c z=u.val)
    (pi : wedgeIndex A c p≤m.val)
    (previous : ∀x∈wedgeOccupants A B c m.val,x=t ∨ x=p) (current : ∀x∈wedgeOccupants A B c u.val,x=z)
    (stage : RunQuad p t (F.ray m) (F.ray u) ∧ 0<planarOrientation p t z ∨
       wedgeIndex A c p<m.val ∧ 0<planarOrientation (F.ray m) p t) :
    RunQuad p t (F.ray m) (F.ray u) ∧ 0<planarOrientation (F.ray u) p z ∧ z 0<p 0 ∧
      z∈convexHull ℝ ({p,t,F.ray m,F.ray u}:Set _) := by
  have clear (a) (aa : a∈A) (ne : a≠c) : a 0≠c 0 := fun e=>ne (xinj (mem_union_left B aa) (mem_union_left B ca) e)
  have pt : p≠t := fun e=>tp.ne (congrArg (fun x : Space 2=>x 0) e.symm)
  have pz : p≠z := by rintro rfl;omega
  have chord {a : Space 2} (aa : a∈B) (rank : m.val≤wedgeIndex A c a ∧ wedgeIndex A c a≤u.val+1) :
      0<planarOrientation (F.ray m) (F.ray u) a := by
    have neg := F.neighboring_chord gp sep no ca clear outer three next aa rank
    rw [orientation_cyclic (F.ray m) (F.ray u) a,orientation_swap (F.ray u) (F.ray m) a]
    linarith
  have top {a : Space 2} (aa : a∈B) (small : wedgeIndex A c a≤m.val) :
      raySlope c (F.ray m)<raySlope c a := by
    have diff := raySlope_ne gp (mem_union_left B ca) (mem_union_left B (F.mem_left m)) (mem_union_right A aa)
      (F.right m).ne (sep _ ca _ aa).ne (fun e=>(sep _ (F.mem_left m) _ aa).ne (congrArg (fun x : Space 2=>x 0) e))
    exact (le_of_not_gt (fun h=>small.not_gt ((F.below_iff m a).mp h))).lt_of_ne diff
  have pr := sep c ca p pb
  have tr := sep c ca t tb
  have zr := sep c ca z zb
  have highP := (orientation_pos_iff_slope_lt (F.right m) pr).mpr (top pb pi)
  have highT := (orientation_pos_iff_slope_lt (F.right m) tr).mpr (top tb ti.le)
  have lowerZ := (F.below_iff m z).mpr (show m.val<wedgeIndex A c z by omega)
  have lowZ := (orientation_pos_iff_slope_lt zr (F.right m)).mpr lowerZ
  have mt := sep _ (F.mem_left m) _ tb
  have mz := sep _ (F.mem_left m) _ zb
  have mp := sep _ (F.mem_left m) _ pb
  have up := sep _ (F.mem_left u) _ pb
  have chordT := chord tb (by omega)
  have chordZ := chord zb (by omega)
  have data : RunQuad p t (F.ray m) (F.ray u) ∧ 0<planarOrientation p t z := by
    rcases stage with first|later
    · exact first
    obtain ⟨earlier,prev⟩ := later
    have order := (orientation_pos_iff_slope_lt (F.right u) (F.right m)).mpr
      (F.descending (show m<u by change m.val<u.val;omega))
    have tpSlope : raySlope c t<raySlope c p := by
      by_contra! bad
      have rank : wedgeIndex A c t≤wedgeIndex A c p :=
        card_le_card (fun a ha=>mem_filter.mpr ⟨(mem_filter.mp ha).1,bad.trans_lt (mem_filter.mp ha).2⟩)
      omega
    exact ⟨propagate_quad mp up tp order highP highT prev chordT,
      propagate_far_turn (F.right m) mp mt mz prev lowZ highT highP
        ((orientation_pos_iff_slope_lt tr pr).mpr tpSlope)
        ((orientation_pos_iff_slope_lt zr pr).mpr (lowerZ.trans (top pb pi)))⟩
  have uz : F.ray u≠z := fun e=>(sep _ (F.mem_left u) _ zb).ne (congrArg (fun x : Space 2=>x 0) e)
  have ud : F.ray u≠p := fun e=>up.ne (congrArg (fun x : Space 2=>x 0) e)
  have reg := orientation_nonzero gp (mem_union_left B (F.mem_left u)) (mem_union_right A pb) (mem_union_right A zb) ud uz pz
  have side : 0<planarOrientation t (F.ray m) z := by
    rw [orientation_cyclic t (F.ray m) z]
    exact straddle_turn (F.right m) mz mt lowZ highT
  exact ⟨data.1,forcing_quad_interior data.1 data.2 side chordZ reg
    (F.run_trial_not_convex gp sep ca no next pb tb zb pt pz ti zi previous current)
    mp up tp (fun e=>pz (xinj (mem_union_right A zb) (mem_union_right A pb) e).symm)⟩

end
end ConvexHoles.ForwardOrder
