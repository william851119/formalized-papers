import ConvexHoles.FlankWindows
import ConvexHoles.FlankReflection
import ConvexHoles.AdjacentIndexSectors

namespace ConvexHoles
open Finset
open scoped Classical
noncomputable section

/-- A double-ended run with an internal sector and six right points has
at least three forward left rays. With just two rays the three sectors
would contain only 2+1+2 points. -/
theorem three_rays_in_double_run {A B : Finset (Space 2)} {c : Space 2} {i k j : ℕ}
    (ik : i<k) (kj : k<j) (fit : j≤(forwardRays A c).card) (six : 6≤B.card)
    (first : (wedgeOccupants A B c i).card=2) (middle : (wedgeOccupants A B c k).card=1)
    (last : (wedgeOccupants A B c j).card=2) : 3≤(forwardRays A c).card := by
  by_contra! small
  have rays : (forwardRays A c).card=2 := by omega
  have ii : i=0 := by omega
  have kk : k=1 := by omega
  have jj : j=2 := by omega
  subst i k j
  have sum := sum_wedge_occupants A B c
  rw [rays] at sum
  simp only [sum_range_succ,sum_range_zero,zero_add,first,middle,last] at sum
  omega

namespace ForwardOrder

variable {A B : Finset (Space 2)} {c : Space 2} (F : ForwardOrder A c)

theorem upper_index_chord (gp : GeneralPosition (A∪B)) (sep : ∀a∈A,∀b∈B,a 0<b 0)
    (no : ¬(dividedHoles A B).Nonempty) (ca : c∈A) (clear : ∀a∈A,a≠c → a 0≠c 0)
    (outer : ∀a∈A,c 0<a 0 → a∈(convexHull ℝ (A:Set _)).extremePoints ℝ)
    (three : 3≤(forwardRays A c).card) {m u : Fin (forwardRays A c).card}
    (step : u.val=m.val+1) {z : Space 2} (zb : z∈B) (idx : wedgeIndex A c z=m.val) :
    planarOrientation (F.ray u) (F.ray m) z<0 := by
  let R := forwardRays A c
  have main := F.consecutive_primitive gp ca sep (l:=m) (h:=u) step
  have turn {i j : Fin R.card} (ij : i<j) : 0<planarOrientation c (F.ray j) (F.ray i) :=
    (orientation_pos_iff_slope_lt (F.right _) (F.right _)).mpr (F.descending ij)
  by_cases first : m.val=0
  · let r : Fin R.card := ⟨2,three⟩
    have next : r.val=u.val+1 := by change 2=u.val+1; omega
    have side := F.consecutive_primitive gp ca sep (l:=u) (h:=r) next
    have highest (a) (aa : a∈A) (ar : c 0<a 0) : raySlope c a≤raySlope c (F.ray m) := by
      let j := F.point.symm ⟨a,mem_filter.mpr ⟨aa,ar⟩⟩
      have eq : F.ray j=a := congrArg Subtype.val (F.point.apply_symm_apply _)
      rw [←eq]
      exact F.descending.antitone (show m ≤ j by change m.val ≤ j.val;omega)
    have top := (wedgeIndex_zero (F.point m).property (fun a ha=>highest a (mem_filter.mp ha).1 (mem_filter.mp ha).2)).mp (idx.trans first)
    have zr := sep c ca z zb
    have distinct := raySlope_ne gp (mem_union_left B ca) (mem_union_left B (F.mem_left m)) (mem_union_right A zb)
      (F.right m).ne zr.ne (fun e=>(sep _ (F.mem_left m) _ zb).ne (congrArg (fun x : Space 2=>x 0) e))
    have above := (orientation_pos_iff_slope_lt (F.right m) zr).mpr (top.lt_of_ne distinct)
    exact upper_flank_terminal_chord gp sep no ca side.first main.first main.last zb
      (outer _ main.first (F.right u)) clear (F.right r) (F.right m) highest side.positive main.positive
      (turn (show m<r by change m.val<2;omega)) side.clean main.clean above (F.right u)
  · let h : Fin R.card := ⟨m.val-1,by have b : m.val<R.card := m.isLt;omega⟩
    have prev : m.val=h.val+1 := by change m.val=m.val-1+1;omega
    have side := F.consecutive_primitive gp ca sep (l:=h) (h:=m) prev
    have zw : z∈wedgeOccupants A B c m.val := mem_filter.mpr ⟨zb,idx⟩
    rw [side.right] at zw
    exact upper_flank_convex_chord gp sep no ca main.first main.last side.last zb
      (outer _ main.last (F.right m)) main.positive side.positive
      (turn (show h<u by change m.val-1<u.val;omega)) main.clean side.clean (mem_filter.mp zw).2

/-- Claim 12.1 in the true fan. Every right vertex in the central sector
or in either immediately adjacent sector lies beyond the central chord,
including at either end of the fan. -/
theorem neighboring_chord (gp : GeneralPosition (A∪B)) (sep : ∀a∈A,∀b∈B,a 0<b 0)
    (no : ¬(dividedHoles A B).Nonempty) (ca : c∈A) (clear : ∀a∈A,a≠c → a 0≠c 0)
    (outer : ∀a∈A,c 0<a 0 → a∈(convexHull ℝ (A:Set _)).extremePoints ℝ)
    (three : 3≤(forwardRays A c).card) {m u : Fin (forwardRays A c).card} (step : u.val=m.val+1)
    {z : Space 2} (zb : z∈B) (near : m.val≤wedgeIndex A c z ∧ wedgeIndex A c z≤u.val+1) :
    planarOrientation (F.ray u) (F.ray m) z<0 := by
  by_cases upper : wedgeIndex A c z=m.val
  · exact F.upper_index_chord gp sep no ca clear outer three step zb upper
  by_cases center : wedgeIndex A c z=u.val
  · have sector := F.consecutive_primitive gp ca sep (l:=m) (h:=u) step
    have zw : z∈wedgeOccupants A B c u.val := mem_filter.mpr ⟨zb,center⟩
    rw [sector.right] at zw
    have far := wedge_beyond_chord sector.positive (mem_filter.mp zw).2
      (sep _ ca _ zb) (sep _ sector.first _ zb) (sep _ sector.last _ zb)
    rw [orientation_swap (F.ray u) z (F.ray m)]
    linarith
  let E := flipHeight
  let A' := A.image E
  let B' := B.image E
  have gp' : GeneralPosition (A'∪B') := by rw [show A'∪B'=(A∪B).image E from (image_union ..).symm];exact generalPosition_linear_image _ _ gp
  have sep' (x) (xa : x∈A') (b) (bb : b∈B') : x 0<b 0 := by
    obtain ⟨a,aa,rfl⟩ := mem_image.mp xa
    obtain ⟨z,zb,rfl⟩ := mem_image.mp bb
    exact sep a aa z zb
  have outer' (x) (xa : x∈A') (xr : E c 0<x 0) : x∈(convexHull ℝ (A':Set _)).extremePoints ℝ := by
    obtain ⟨a,aa,rfl⟩ := mem_image.mp xa
    exact (extreme_linear_iff E A a).mpr (outer a aa xr)
  have clear' (x) (xa : x∈A') (ne : x≠E c) : x 0≠E c 0 := by
    obtain ⟨a,aa,rfl⟩ := mem_image.mp xa
    exact clear a aa (fun e=>ne (congrArg E e))
  have card : (forwardRays A' (E c)).card=(forwardRays A c).card := by
    simp [A',E,flipHeight_forward,card_image_of_injective _ flipHeight.injective]
  let N := (forwardRays A c).card
  have sizeU : u.val<N := u.isLt
  have sizeM : m.val<N := m.isLt
  let m' : Fin (forwardRays A' (E c)).card := ⟨N-1-u.val,by rw [card];change N-1-u.val<N;omega⟩
  let u' : Fin (forwardRays A' (E c)).card := ⟨N-1-m.val,by rw [card];change N-1-m.val<N;omega⟩
  have mc : E c∈A' := mem_image_of_mem E ca
  obtain ⟨G⟩ := forward_order (generalPosition_subset gp' (subset_union_left (s₁:=A') (s₂:=B'))) mc
  have top := F.flip_ray_at G u m' (by change N-1-u.val+u.val+1=N;omega)
  have bottom := F.flip_ray_at G m u' (by change N-1-m.val+m.val+1=N;omega)
  have zrank := flipHeight_index gp ca zb sep
  have orig : wedgeIndex A c z=u.val+1 := by omega
  have zid : wedgeIndex A' (E c) (E z)=m'.val := by
    change wedgeIndex (A.image flipHeight) (flipHeight c) (flipHeight z)=N-1-u.val
    change _+_=N at zrank
    omega
  have answer := G.upper_index_chord gp' sep' (no_divided_holes_linear E no) mc clear' outer'
    (card ▸ three) (m:=m') (u:=u') (by change N-1-m.val=N-1-u.val+1;omega) (mem_image_of_mem E zb) zid
  rwa [bottom,top,flipHeight_turn] at answer

end ForwardOrder
end
end ConvexHoles
