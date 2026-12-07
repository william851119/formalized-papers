import ConvexHoles.CornerHole

namespace ConvexHoles
open Set Finset
open scoped Classical
noncomputable section

def CleanHole {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S A : Finset E) : Prop :=
  A ⊆ S ∧ ConvexPosition A ∧ ∀ x ∈ S, x ∈ convexHull ℝ (A : Set E) → x ∈ A

def FiberBound {n : ℕ} (S : Finset (Space n)) (K : ℕ) : Prop :=
  ∀ i : Fin n, ∀ t : ℝ, (S.filter (fun x => x i = t)).card ≤ K

end
end ConvexHoles
