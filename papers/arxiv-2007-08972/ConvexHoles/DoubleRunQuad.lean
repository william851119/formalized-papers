import ConvexHoles.WedgeComparison
import ConvexHoles.WedgeOrder

namespace ConvexHoles
open Finset
open scoped Classical
noncomputable section

/-- Claim 12.2. The two points of the first double sector and the next
two left vertices form a counterclockwise quadrilateral once the chord
bounds of Claim 12.1 are applied. -/
theorem double_run_initial_quad {A B : Finset (Space 2)} (gp : GeneralPosition (A∪B))
    (no : ¬(dividedHoles A B).Nonempty) (sep : ∀a∈A,∀b∈B,a 0<b 0)
    {c h m l p q : Space 2} (ca : c∈A) (ha : h∈A) (ma : m∈A) (la : l∈A) (pb : p∈B) (qb : q∈B)
    (turn : 0<planarOrientation c m h) (clean : ∀x∈A,x∈planarWedge c m h → x=c ∨ x=m ∨ x=h)
    (qw : q∈planarWedge c m h) (pw : p∈planarWedge c m h)
    (first : ∀y∈B,y∈planarWedge c m h → q 0≤y 0) (later : q 0<p 0)
    (chordP : 0<planarOrientation m l p) (chordQ : 0<planarOrientation m l q) :
    0<planarOrientation p q m ∧ 0<planarOrientation p q l ∧
      0<planarOrientation p m l ∧ 0<planarOrientation q m l := by
  let L := (EuclideanSpace.proj (𝕜:=ℝ) (ι:=Fin 2) 0).toLinearMap.toAffineMap
  have inside := wedge_triangle_of_no_pentagon gp no L sep ca ma ha qb pb turn clean qw pw first later
  have pqm : 0<planarOrientation p q m := by rw [←orientation_cyclic m p q]; exact inside.2.1
  have pml : 0<planarOrientation p m l := by rwa [orientation_cyclic p m l]
  have qml : 0<planarOrientation q m l := by rwa [orientation_cyclic q m l]
  have pm := sep m ma p pb
  have pl := sep l la p pb
  have sign {x y : Space 2} (lx : x 0<p 0) (ly : y 0<p 0) :
      0<planarOrientation p x y ↔ raySlope p x<raySlope p y := by
    rw [orientation_eq_slope_difference lx.ne.symm ly.ne.symm,
      mul_pos_iff_of_pos_left (mul_pos_of_neg_of_neg (sub_neg.mpr lx) (sub_neg.mpr ly)),sub_pos]
  exact ⟨pqm,(sign later pl).mpr (((sign later pm).mp pqm).trans ((sign pm pl).mp pml)),pml,qml⟩

end
end ConvexHoles
