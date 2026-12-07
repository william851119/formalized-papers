import ConvexHoles.HexagonNeighborEdge
import ConvexHoles.HexagonCoverage

namespace ConvexHoles.Hexagon
open Finset
open scoped Classical
noncomputable section

/-- An outer point lies in the three-sector precisely when its ray from
the apex lies between the two rays through the base endpoints. -/
theorem sector_iff_cone {u v w x : Pt} (area : 0<planarOrientation w u v)
    (outside : x∉convexHull ℝ ({w,u,v}:Set Pt)) :
    x∈threeSector v w u ↔ InCone w u v x := by
  constructor
  · intro m
    exact ⟨m.2.2,(orientation_cyclic v w x) ▸ m.1⟩
  · intro cone
    have front := outside_face (C:=({w,u,v}:Set Pt)) (c:=u) (e:=v) (d:=w) (by simp) (by simp)
      (subset_convexHull ℝ _ (by simp)) outside area cone
    have middle : 0<planarOrientation v u x := by rw [orientation_cyclic,orientation_swap]; exact neg_pos.mpr front
    exact ⟨(orientation_cyclic v w x).symm ▸ cone.2,middle,cone.1⟩

theorem signed_between {s : ℝ} {w u v z a y : Pt}
    (za : 0<sArea s w z a) (zy : 0<sArea s w z y) (ya : 0≤sArea s w y a)
    (uZ : 0<sArea s w u z) (zV : 0<sArea s w z v)
    (uA : 0<sArea s w u a) (aV : 0<sArea s w a v) :
    0<sArea s w u y ∧ 0<sArea s w y v := by
  have left : sArea s w z a*sArea s w u y =
      sArea s w y a*sArea s w u z+sArea s w z y*sArea s w u a := by
    unfold sArea planarOrientation; ring
  have right : sArea s w z a*sArea s w y v =
      sArea s w y a*sArea s w z v+sArea s w z y*sArea s w a v := by
    unfold sArea planarOrientation; ring
  exact ⟨pos_of_mul_pos_right (left ▸ add_pos_of_nonneg_of_pos (mul_nonneg ya uZ.le) (mul_pos zy uA)) za.le,
    pos_of_mul_pos_right (right ▸ add_pos_of_nonneg_of_pos (mul_nonneg ya zV.le) (mul_pos zy aV)) za.le⟩

private theorem arc_next {s : ℝ} (sign : s=1 ∨ s= -1) {w u v z a y : Pt}
    (za : 0<sArea s w z a) (zy : 0<sArea s w z y) (zya : 0≤sArea s z y a)
    (extreme : a≠y → a∉convexHull ℝ ({w,z,y}:Set Pt))
    (uZ : 0<sArea s w u z) (zV : 0<sArea s w z v)
    (uA : 0<sArea s w u a) (aV : 0<sArea s w a v) :
    0<sArea s w u y ∧ 0<sArea s w y v := by
  by_cases same : a=y
  · exact same ▸ ⟨uA,aV⟩
  apply signed_between za zy _ uZ zV uA aV
  by_contra! neg
  have yw : 0<sArea s y w a := by rw [s_swap]; exact neg_pos.mpr neg
  exact extreme same ((signed_triangle sign zy).mpr ⟨za.le,zya,yw.le⟩)

/-- If an outer polygon has two vertices in an aperture based at an
interior point, one cyclic neighbor of either vertex is in that aperture.
This gives the connected-arc consequence needed for the unmatched point. -/
theorem sector_boundary_neighbor {n : ℕ} [NeZero n] (size : 3≤n) {P : Fin n ↪ Pt} {A V : Finset Pt}
    (image : univ.image P=A) (pt : PositiveTurns P) (gp : GeneralPosition V) (av : A⊆V)
    (conv : ConvexPosition A) {w u v a : Pt} (wh : w∈convexHull ℝ (A:Set Pt)) (wv : w∈V)
    (wo : w∉A) (aa : a∈A) {j k : Fin n} (prev : successor j=k) (different : a≠P k)
    (za : InCone w u v (P k)) (ac : InCone w u v a) :
    InCone w u v (P j) ∨ InCone w u v (P (successor k)) := by
  have mem (i) : P i∈A := image ▸ mem_image_of_mem P (mem_univ i)
  have rng : Set.range P=(A:Set Pt) := by ext z; simp [←image]
  have two : 2≤n := by omega
  have edge (i) : 0<planarOrientation w (P i) (P (successor i)) := by
    rw [orientation_cyclic]
    apply lt_of_le_of_ne (edge_side two pt i (rng ▸ wh))
    exact (orientation_nonzero gp (av (mem _)) (av (mem _)) wv (P.injective.ne (successor_ne two i).symm)
      (fun e => wo (e ▸ mem _)) (fun e => wo (e ▸ mem _))).symm
  have ws : w≠a := fun e => wo (e ▸ aa)
  have nz := orientation_nonzero gp wv (av (mem k)) (av aa) (fun e => wo (e ▸ mem k)) ws different.symm
  have outside (i : Fin n) (ne : P k≠P i) (yi : a≠P i) : a∉convexHull ℝ ({w,P k,P i}:Set Pt) := by
    exact extreme_outside_triangle conv aa wh (mem k) (mem i) ws.symm yi different
  have aa' : a∈convexHull ℝ (Set.range P) := by rw [rng]; exact subset_convexHull ℝ _ aa
  have side (i) := edge_side two pt i aa'
  rcases lt_or_gt_of_ne nz with back|ahead
  · left
    have flip (p q b : Pt) : planarOrientation p q b= -planarOrientation q p b := by unfold planarOrientation; ring
    have flip' (p q b : Pt) : planarOrientation p q b= -planarOrientation p b q := orientation_swap p b q
    have pre : 0<planarOrientation w (P j) (P k) := prev ▸ edge j
    have preS : 0≤planarOrientation (P j) (P k) a := prev ▸ side j
    have ans := arc_next (s:= -1) (Or.inr rfl) (w:=w) (u:=v) (v:=u) (z:=P k) (a:=a) (y:=P j)
      (by simpa [sArea] using back) (by simpa [sArea,flip' w (P k) (P j)] using pre)
      (by simpa [sArea,flip (P k) (P j) a] using preS)
      (outside j (prev ▸ P.injective.ne (successor_ne two j)))
      (by simpa [sArea,flip' w v (P k)] using za.2) (by simpa [sArea,flip' w (P k) u] using za.1)
      (by simpa [sArea,flip' w v a] using ac.2) (by simpa [sArea,flip' w a u] using ac.1)
    exact ⟨by simpa [sArea,flip' w (P j) u] using ans.2,by simpa [sArea,flip' w v (P j)] using ans.1⟩
  · right
    have ans := arc_next (s:=1) (Or.inl rfl) (w:=w) (u:=u) (v:=v) (z:=P k) (a:=a) (y:=P (successor k))
      (by simpa [sArea] using ahead) (by simpa [sArea] using edge k) (by simpa [sArea] using side k)
      (outside _ (P.injective.ne (successor_ne two k).symm))
      (by simpa [sArea] using za.1) (by simpa [sArea] using za.2)
      (by simpa [sArea] using ac.1) (by simpa [sArea] using ac.2)
    simpa [InCone,sArea] using ans

end
end ConvexHoles.Hexagon
