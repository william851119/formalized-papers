import Oddtown.Projective
import Oddtown.Basic
import Mathlib.FieldTheory.Finite.Basic

namespace Oddtown.Projective
open Finset
open scoped Classical
noncomputable section

/-- Section 2.2. The thirteen line complements of PG(2,3) give the paper's
6-Oddtown of size thirteen on thirteen ground elements. -/
theorem plane_three :
    let P := Point (ZMod 3) 3
    let F := (univ : Finset P).image (fun x => support x)
    Fintype.card P=13 ∧ F.card=13 ∧ IsOddtown 6 F := by
  dsimp only
  have pts : Fintype.card (Point (ZMod 3) 3)=13 := by rw [card_points,ZMod.card]; decide
  have self (x : Point (ZMod 3) 3) : (support x).card=9 := by rw [card_support,ZMod.card]; decide
  have inter {x y : Point (ZMod 3) 3} (ne : x≠y) : (support x∩support y).card=6 := by
    rw [card_inter_support ne,ZMod.card]; decide
  have inj : Function.Injective (support (K:=ZMod 3) (s:=3)) := by
    intro x y eq; by_contra ne
    have := inter ne; rw [eq,inter_self,self] at this; contradiction
  refine ⟨pts,by rw [card_image_of_injective _ inj,card_univ,pts],?_,?_⟩
  · intro S hS; obtain ⟨x,_,rfl⟩ := mem_image.mp hS; rw [self]; decide
  · intro S hS T hT ne
    obtain ⟨x,_,rfl⟩ := mem_image.mp hS
    obtain ⟨y,_,rfl⟩ := mem_image.mp hT
    rw [inter (fun eq => ne (congrArg _ eq))]

end
end Oddtown.Projective
