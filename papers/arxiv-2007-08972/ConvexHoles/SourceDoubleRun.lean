import ConvexHoles.CriticalDoubleRun
import ConvexHoles.FirstStepTurn

namespace ConvexHoles
open Finset
open scoped Classical
noncomputable section

private theorem first_double_side {A B : Finset (Space 2)} {c : Space 2} (gp : GeneralPosition (A∪B))
    (sep : ∀a∈A,∀b∈B,a 0<b 0) (no : ¬(dividedHoles A B).Nonempty)
    (xinj : Set.InjOn (fun x : Space 2=>x 0) (A∪B:Finset _)) (ca : c∈A)
    (inner : c∉(convexHull ℝ (A:Set _)).extremePoints ℝ)
    (outer : ∀a∈A,c 0<a 0 → a∈(convexHull ℝ (A:Set _)).extremePoints ℝ)
    (three : 3≤(forwardRays A c).card) : FirstDoubleSide A B c := by
  intro i next p q r s first near middle after
  obtain ⟨F⟩ := forward_order (generalPosition_subset gp (subset_union_left (s₁:=A) (s₂:=B))) ca
  let m : Fin (forwardRays A c).card := ⟨i,by omega⟩
  let v : Fin (forwardRays A c).card := ⟨i+1,by omega⟩
  exact F.first_step_turn gp sep no xinj ca inner outer three (m:=m) (v:=v) rfl next first near middle after

private theorem first_double_both {A B : Finset (Space 2)} {c : Space 2} (gp : GeneralPosition (A∪B))
    (sep : ∀a∈A,∀b∈B,a 0<b 0) (no : ¬(dividedHoles A B).Nonempty)
    (xinj : Set.InjOn (fun x : Space 2=>x 0) (A∪B:Finset _)) (ca : c∈A)
    (inner : c∉(convexHull ℝ (A:Set _)).extremePoints ℝ)
    (outer : ∀a∈A,c 0<a 0 → a∈(convexHull ℝ (A:Set _)).extremePoints ℝ)
    (three : 3≤(forwardRays A c).card) : FirstDoubleSide A B c ∧
      FirstDoubleSide (A.image flipHeight) (B.image flipHeight) (flipHeight c) := by
  refine ⟨first_double_side gp sep no xinj ca inner outer three,?_⟩
  refine first_double_side ?_ ?_ (no_divided_holes_linear flipHeight no) ?_
    (mem_image_of_mem _ ca) (fun ex=>inner ((extreme_linear_iff flipHeight A _).mp ex)) ?_ ?_
  · rw [←Finset.image_union]
    exact generalPosition_linear_image _ _ gp
  · intro x hx y hy
    obtain ⟨a,aa,rfl⟩ := mem_image.mp hx
    obtain ⟨b,bb,rfl⟩ := mem_image.mp hy
    exact sep a aa b bb
  · intro x hx y hy eq
    rw [←Finset.image_union] at hx hy
    obtain ⟨a,aa,rfl⟩ := mem_image.mp hx
    obtain ⟨b,bb,rfl⟩ := mem_image.mp hy
    exact congrArg flipHeight (xinj aa bb eq)
  · intro x hx right
    obtain ⟨a,aa,rfl⟩ := mem_image.mp hx
    exact (extreme_linear_iff _ _ _).mpr (outer a aa right)
  · simpa only [flipHeight_forward,card_image_of_injective _ flipHeight.injective] using three

/-- Lemma 12 for all nonadjacent double sectors, including either terminal
sector, in the original general-position configuration. -/
theorem nonadjacent_divided_pentagon {A B : Finset (Space 2)} {c : Space 2}
    (gp : GeneralPosition (A∪B)) (sep : ∀a∈A,∀b∈B,a 0<b 0)
    (xinj : Set.InjOn (fun p : Space 2=>p 0) (A∪B:Finset _)) (ca : c∈A)
    (inner : c∉(convexHull ℝ (A:Set _)).extremePoints ℝ)
    (rightmost : ∀a∈A,a∉(convexHull ℝ (A:Set _)).extremePoints ℝ → a 0≤c 0)
    (six : 6≤B.card) {i j : ℕ} (span : i+1<j) (fit : j≤(forwardRays A c).card)
    (first : (wedgeOccupants A B c i).card=2) (last : (wedgeOccupants A B c j).card=2)
    (single : ∀k,i<k → k<j → (wedgeOccupants A B c k).card=1) : (dividedHoles A B).Nonempty := by
  by_contra no
  have out (a) (aa : a∈A) (r : c 0<a 0) : a∈(convexHull ℝ (A:Set _)).extremePoints ℝ :=
    not_not.mp (fun n=>(rightmost a aa n).not_gt r)
  have three := three_rays_in_double_run (k:=i+1) (by omega) span fit six first (single _ (by omega) span) last
  obtain ⟨forward,reverse⟩ := first_double_both gp sep no xinj ca inner out three
  exact nonadjacent_double_run gp sep no xinj ca inner out six forward reverse span fit first last single

/-- Claim 12.4 with its first comparison supplied by the proved
first-step obstruction, for every singleton between the two doubles. -/
theorem double_run_interior {A B : Finset (Space 2)} {c : Space 2} (F : ForwardOrder A c)
    (gp : GeneralPosition (A∪B)) (sep : ∀a∈A,∀b∈B,a 0<b 0) (no : ¬(dividedHoles A B).Nonempty)
    (xinj : Set.InjOn (fun p : Space 2=>p 0) (A∪B:Finset _)) (ca : c∈A)
    (inner : c∉(convexHull ℝ (A:Set _)).extremePoints ℝ)
    (rightmost : ∀a∈A,a∉(convexHull ℝ (A:Set _)).extremePoints ℝ → a 0≤c 0)
    {i j : ℕ} (span : i+1<j) (fit : j≤(forwardRays A c).card) (six : 6≤B.card)
    {p q : Space 2} (b : ℕ → Space 2) (first : wedgeOccupants A B c i={p,q}) (near : q 0<p 0)
    (single : ∀k,i<k → k<j → wedgeOccupants A B c k={b k}) (last : (wedgeOccupants A B c j).card=2) :
    ∀k (lo : i<k) (hi : k<j),ForwardOrder.RunInterior p (if k=i+1 then q else b (k-1))
      (F.ray ⟨k-1,by omega⟩) (F.ray ⟨k,by omega⟩) (b k) := by
  have outer (a) (aa : a∈A) (r : c 0<a 0) : a∈(convexHull ℝ (A:Set _)).extremePoints ℝ :=
    not_not.mp (fun n=>(rightmost a aa n).not_gt r)
  have pq : p≠q := fun e=>near.ne (congrArg (fun x : Space 2=>x 0) e.symm)
  have size : (wedgeOccupants A B c i).card=2 := by rw [first];simp [pq]
  have three := three_rays_in_double_run (k:=i+1) (by omega) span fit six size
    (by rw [single _ (by omega) span];simp) last
  apply F.double_run_induction gp sep no xinj ca inner outer span fit six b first near single last
  have occupied : (wedgeOccupants A B c (i+2)).Nonempty := by
    by_cases edge : i+2=j
    · rw [edge];exact card_pos.mp (by omega)
    · rw [single _ (by omega) (by omega)]
      exact singleton_nonempty _
  obtain ⟨s,sm⟩ := occupied
  have turn := first_double_side gp sep no xinj ca inner outer three i (by omega) p q _ s
    first near (single _ (by omega) span) sm
  rw [orientation_cyclic p q _,orientation_swap q p _]
  linarith

/-- The complete forbidden-run implication used by both critical
propositions, for all run lengths and both terminal sectors. -/
theorem critical_no_double_run {A B : Finset (Space 2)} {c : Space 2}
    (gp : GeneralPosition (A∪B)) (sep : ∀a∈A,∀b∈B,a 0<b 0)
    (xinj : Set.InjOn (fun p : Space 2=>p 0) (A∪B:Finset _)) (ca : c∈A)
    (inner : c∉(convexHull ℝ (A:Set _)).extremePoints ℝ)
    (rightmost : ∀a∈A,a∉(convexHull ℝ (A:Set _)).extremePoints ℝ → a 0≤c 0)
    (crit : CriticalSplit A B) (na : ¬ConvexPosition A) (nb : ¬ConvexPosition B)
    (outer : (outerIn A B).card=2 ∨ (outerIn B A).card=2) (six : 6≤B.card)
    (no : ¬(dividedHoles A B).Nonempty) :
    NoDoubleRun (fun k=>(wedgeOccupants A B c k).card) ((forwardRays A c).card+1) :=
  critical_no_double_run_of_first_sides gp sep xinj ca inner rightmost crit na nb outer six no
    (first_double_both gp sep no xinj ca inner (fun a aa r=>not_not.mp (fun n=>(rightmost a aa n).not_gt r)))

end
end ConvexHoles
