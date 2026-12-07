import ConvexHoles.ThreeWedgeCone
import ConvexHoles.CriticalWedgeIndex
import ConvexHoles.VerifiedSigns.L15S5R4.Part03
import ConvexHoles.VerifiedSigns.L15S5R5.Part11

namespace ConvexHoles
open Finset
open scoped Classical
noncomputable section

/-- Lemma 18(i), using a finite cone test for the six-point truncation. -/
theorem lemma_eighteen_i {A B : Finset (Space 2)} {c : Space 2} (ca : c∈A)
    (gp : GeneralPosition (A∪B)) (L : Space 2 →ₗ[ℝ] ℝ)
    (sep : ∀a∈A,∀b∈B,L a<L b) (none : ¬(dividedHoles A B).Nonempty) :
    ThreeWindowBound A B c :=
  three_wedge_bound_from_cone ABH.L15S5R4.Proof.finite ABH.L15S5R5.Proof.finite ca gp L sep none

/-- Lemma 20, including both terminal wedges when the left side has two
outer vertices. -/
theorem lemma_twenty {A B : Finset (Space 2)} (gp : GeneralPosition (A∪B))
    (size : 6≤A.card) (apart : ∀x∈A,∀y∈B,x 0<y 0) (nb : ¬ConvexPosition B)
    (critical : CriticalSplit A B) {c : Space 2} (ca : c∈A)
    (inner : c∉(convexHull ℝ (A : Set _)).extremePoints ℝ)
    (clear : ∀a∈A,a≠c → a 0≠c 0) (no : ¬(dividedHoles A B).Nonempty)
    {i : ℕ} (inRange : i≤(forwardRays A c).card)
    (eligible : (0 < i ∧ i < (forwardRays A c).card) ∨ 2≤(outerIn A B).card) :
    (wedgeOccupants A B c i).card≤3 :=
  critical_wedge_occupants gp size apart nb critical ca inner clear inRange eligible
    (three_wedge_cap_of_bound (lemma_eighteen_i ca gp
      (EuclideanSpace.proj (𝕜:=ℝ) (ι:=Fin 2) 0).toLinearMap apart no))

end
end ConvexHoles
