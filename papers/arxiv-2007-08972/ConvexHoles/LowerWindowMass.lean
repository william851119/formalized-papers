import ConvexHoles.VerticalWedgeReflection
import ConvexHoles.UpperWindowMass

namespace ConvexHoles
open Finset
open scoped Classical
noncomputable section

/-- Reversing the oriented order on the dividing line gives the lower
terminal window with the same sharp four-point threshold. -/
theorem four_lower_mass (sixFive : FiniteWedgeBound 6 5 false false)
    (fiveFive : FiniteWedgeBound 5 5 true false)
    {A B : Finset (Space 2)} {c : Space 2} (gp : GeneralPosition (A∪B)) (ca : c∈A)
    (sep : ∀a∈A,∀b∈B,a 0<b 0)
    (inj : Set.InjOn (fun x : Space 2=>x 0) ((A∪B : Finset _):Set _))
    (inner : c∉(convexHull ℝ (A:Set _)).extremePoints ℝ)
    (last : ∀a∈A,a∉(convexHull ℝ (A:Set _)).extremePoints ℝ → a 0≤c 0)
    (crit : CriticalSplit A B) (na : ¬ConvexPosition A) (two : (outerIn B A).card=2)
    (rightSize : 5≤B.card) (none : ¬(dividedHoles A B).Nonempty)
    (room : 4≤(forwardRays A c).card) {i : ℕ} (index : i≤(forwardRays A c).card)
    (end_ : (forwardRays A c).card ≤ i+3) (heavy : 3≤(wedgeOccupants A B c i).card) :
    (∑j∈range 4,(wedgeOccupants A B c (((forwardRays A c).card-3)+j)).card)≤4 := by
  let g := flipHeight
  have gp' : GeneralPosition (A.image g ∪ B.image g) := by
    rw [←Finset.image_union]
    exact generalPosition_linear_image g _ gp
  have ca' : g c∈A.image g := mem_image_of_mem _ ca
  have sep' : ∀a∈A.image g,∀b∈B.image g,a 0<b 0 := by
    intro _ am _ bm
    obtain ⟨x,xa,rfl⟩ := mem_image.mp am
    obtain ⟨y,yb,rfl⟩ := mem_image.mp bm
    exact sep x xa y yb
  have inj' : Set.InjOn (fun x : Space 2=>x 0) (A.image g ∪ B.image g : Finset _) := by
    rw [←Finset.image_union]
    intro _ xm _ ym eq
    obtain ⟨x,xx,rfl⟩ := mem_image.mp xm
    obtain ⟨y,yy,rfl⟩ := mem_image.mp ym
    exact congrArg g (inj xx yy eq)
  have last' : ∀a∈A.image g,a∉(convexHull ℝ (A.image g:Set _)).extremePoints ℝ → a 0≤g c 0 := by
    intro _ am
    obtain ⟨x,xa,rfl⟩ := mem_image.mp am
    rw [extreme_linear_iff]
    exact last x xa
  have n : (forwardRays (A.image g) (g c)).card=(forwardRays A c).card := by
    simp [g,card_image_of_injective _ flipHeight.injective]
  have rev := flipHeight_occupants gp ca sep (i:=(forwardRays A c).card-i) (Nat.sub_le ..)
  rw [show (forwardRays A c).card-((forwardRays A c).card-i)=i by omega] at rev
  obtain ⟨F⟩ := forward_order (generalPosition_subset gp' Finset.subset_union_left) ca'
  have bound := F.four_upper_mass sixFive fiveFive gp' ca' sep' inj'
    (fun p=>inner ((extreme_linear_iff g A c).mp p)) last' (critical_linear_image g crit)
    (fun h=>na ((convexPosition_linear_image_iff g A).mp h))
    (by simpa only [outer_linear_image,card_image_of_injective _ g.injective] using two)
    (by simpa only [card_image_of_injective _ g.injective] using rightSize)
    (no_divided_holes_linear g none) (n ▸ room)
    (show (forwardRays A c).card-i<4 by omega) (rev ▸ heavy)
  have eq (j) (hj : j<4) :=
    flipHeight_occupants gp ca sep (i:=j) (show j≤(forwardRays A c).card by omega)
  dsimp only [g] at bound
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,Nat.zero_add] at bound ⊢
  rw [eq 0 (by decide),eq 1 (by decide),eq 2 (by decide),eq 3 (by decide)] at bound
  let N := (forwardRays A c).card
  have hr : 4≤N := room
  let w (j : ℕ) := (wedgeOccupants A B c j).card
  change w (N-3+0)+w (N-3+1)+w (N-3+2)+w (N-3+3)≤4
  change w (N-0)+w (N-1)+w (N-2)+w (N-3)≤4 at bound
  simp only [Nat.add_zero,show N-3+1=N-2 by omega,show N-3+2=N-1 by omega,
    show N-3+3=N by omega,Nat.sub_zero] at bound ⊢
  omega

end
end ConvexHoles
