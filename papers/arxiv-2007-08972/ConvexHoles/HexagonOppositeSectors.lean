import ConvexHoles.HexagonVacantPentagon

namespace ConvexHoles.Hexagon
open Finset
open scoped Classical
noncomputable section

/-- Points in the sectors across two opposite edges of an empty
quadrilateral force a genuine six-hole, allowing either added point to
be replaced by another point of the original finite set. -/
theorem opposite_extensions {V : Finset Pt} (gp : GeneralPosition V) {a b c d x z : Pt}
    (abc : 0<planarOrientation a b c) (abd : 0<planarOrientation a b d)
    (acd : 0<planarOrientation a c d) (bcd : 0<planarOrientation b c d)
    (hole : IsHole V ({a,b,c,d}:Finset Pt)) (xv : x∈V) (zv : z∈V)
    (xs : x∈quadrilateralSector a b c d) (zs : z∈quadrilateralSector c d a b) :
    ∃H : Finset Pt,H.card=6 ∧ IsHole V H := by
  let Q : Finset Pt := {a,b,c,d}
  have xq : x∉Q := by
    intro h
    have ev : x=a ∨ x=b ∨ x=c ∨ x=d := by simpa [Q] using h
    obtain ⟨i,_,k⟩ := xs
    rcases ev with rfl|rfl|rfl|rfl <;> simp_all
  have re : insert x Q={a,b,c,d,x} := by ext t; simp only [Q,mem_insert,mem_singleton]; tauto
  obtain ⟨y,yv,yq,new,inside⟩ := extend_hole gp hole xv xq (re ▸ convex_five_in_sector abc abd acd bcd xs)
  have yout : y∉convexHull ℝ (Q:Set Pt) := fun h => yq (points_in_hole_hull gp hole yv h)
  rw [re] at inside
  have weak := outside_quad abc abd acd bcd xs (by simpa using inside) (by simpa [Q] using yout)
  have nz {p t : Pt} (pm : p∈Q) (tm : t∈Q) (pt : p≠t) := orientation_nonzero gp (hole.1 pm)
    (hole.1 tm) yv pt (fun eq => yq (eq ▸ pm)) (fun eq => yq (eq ▸ tm))
  have ab : a≠b := fun eq => by subst b; simp [planarOrientation] at abc
  have cd : c≠d := fun eq => by subst d; simp at bcd
  have ys : y∈quadrilateralSector a b c d :=
    ⟨lt_of_le_of_ne weak.1 (nz (by simp [Q]) (by simp [Q]) ab).symm,weak.2.1,
      lt_of_le_of_ne weak.2.2 (nz (by simp [Q]) (by simp [Q]) cd).symm⟩
  obtain ⟨acy,bcy,bdy⟩ := sector_remaining abc abd acd bcd ys
  obtain ⟨aby,ady,cdy⟩ := ys
  let p : Fin 5 → Pt := ![c,d,y,a,b]
  have pos : PositiveTurns p := by
    have cda := orientation_cyclic a c d ▸ acd
    have cdb := orientation_cyclic b c d ▸ bcd
    have cya := orientation_cyclic a c y ▸ acy
    have cyb := orientation_cyclic b c y ▸ bcy
    have cab := (orientation_cyclic c a b).symm ▸ abc
    have dya := orientation_cyclic a d y ▸ ady
    have dyb := orientation_cyclic b d y ▸ bdy
    have dab := (orientation_cyclic d a b).symm ▸ abd
    have yab := (orientation_cyclic y a b).symm ▸ aby
    intro i j k ij jk
    fin_cases i <;> fin_cases j <;> fin_cases k <;> first | (exfalso; revert jk ij; decide) | assumption
  let f : Fin 5 ↪ Pt := ⟨p,injective_of_turns (by decide) pos⟩
  have eq : univ.image f=insert y Q := by
    ext t
    simp only [Q,mem_insert,mem_singleton]
    simp [f,p,Fin.univ_succ,eq_comm,or_assoc,or_left_comm,or_comm]
  exact six_hole_of_pentagon_sector gp f pos (eq ▸ new) zv zs

end
end ConvexHoles.Hexagon
