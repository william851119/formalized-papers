import ConvexHoles.TripleWedgeTriangle
import ConvexHoles.WedgeOccupantSectors

namespace ConvexHoles
open Finset
open scoped Classical
noncomputable section

/-- Every index of size at least three contains the three globally first
right points; this form applies also at the top and bottom of the fan. -/
theorem heavy_index_first_three {A B : Finset (Space 2)} {c : Space 2} (gp : GeneralPosition (A∪B))
    (ca : c∈A) (apart : ∀x∈A,∀y∈B,x 0<y 0)
    (inj : Set.InjOn (fun x : Space 2=>x 0) ((A∪B : Finset _):Set _))
    (inner : c∉(convexHull ℝ (A:Set _)).extremePoints ℝ) (crit : CriticalSplit A B)
    (na : ¬ConvexPosition A) (two : (outerIn B A).card=2) (size : 5≤B.card)
    (no : ¬(dividedHoles A B).Nonempty) {i : ℕ} (range : i≤(forwardRays A c).card)
    (many : 3≤(wedgeOccupants A B c i).card) :
    ∃T : Finset (Space 2), T⊆wedgeOccupants A B c i ∧ T.card=3 ∧
      ∀p∈T,∀q∈B,q∉T → p 0<q 0 := by
  have clear (a) (aa : a∈A) (ne : a≠c) : a 0≠c 0 := fun eq=>
    ne (inj (mem_union_left B aa) (mem_union_left B ca) eq)
  obtain ⟨u,ua,v,va,ori,adj,eq⟩ := occupant_sector_eq gp ca apart inner clear range (card_pos.mp (by omega))
  let h := (EuclideanSpace.proj (𝕜:=ℝ) (ι:=Fin 2) 0).toLinearMap
  obtain ⟨T,tb,three,sector,first⟩ := heavy_wedge_first_three gp no h inj apart crit na two size ca ua va ori
    adj (eq ▸ many)
  exact ⟨T,fun p pm=>eq ▸ mem_filter.mpr ⟨tb pm,sector p pm⟩,three,first⟩

/-- Claim 22.4, at most one of the actual wedge-index fibers has size
at least three. -/
theorem heavy_index_unique {A B : Finset (Space 2)} {c : Space 2} (gp : GeneralPosition (A∪B))
    (ca : c∈A) (apart : ∀x∈A,∀y∈B,x 0<y 0)
    (inj : Set.InjOn (fun x : Space 2=>x 0) ((A∪B : Finset _):Set _))
    (inner : c∉(convexHull ℝ (A:Set _)).extremePoints ℝ) (crit : CriticalSplit A B)
    (na : ¬ConvexPosition A) (two : (outerIn B A).card=2) (size : 5≤B.card)
    (no : ¬(dividedHoles A B).Nonempty) {i j : ℕ}
    (ir : i≤(forwardRays A c).card) (jr : j≤(forwardRays A c).card)
    (hi : 3≤(wedgeOccupants A B c i).card) (hj : 3≤(wedgeOccupants A B c j).card) : i=j := by
  by_contra diff
  obtain ⟨S,si,sz,fs⟩ := heavy_index_first_three gp ca apart inj inner crit na two size no ir hi
  obtain ⟨T,tj,tz,ft⟩ := heavy_index_first_three gp ca apart inj inner crit na two size no jr hj
  obtain ⟨x,xs⟩ := card_pos.mp (show 0<S.card by omega)
  obtain ⟨y,yt⟩ := card_pos.mp (show 0<T.card by omega)
  obtain ⟨xb,xi⟩ := mem_filter.mp (si xs)
  obtain ⟨yb,yj⟩ := mem_filter.mp (tj yt)
  have notS : y∉S := fun ys=>diff ((mem_filter.mp (si ys)).2.symm.trans yj)
  have notT : x∉T := fun xt=>diff (xi.symm.trans (mem_filter.mp (tj xt)).2)
  exact (fs x xs y yb notS).not_gt (ft y yt x xb notT)

end
end ConvexHoles
