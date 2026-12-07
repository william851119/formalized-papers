import ConvexHoles.ConeTransfer
import ConvexHoles.ConeCertificate.Part06

namespace ConvexHoles
open Finset
open scoped Classical

/-- The six-point right truncation in Lemma 18(i) forces a divided
pentagon whenever the five convex left vertices and the six right points
all lie in a single closed wedge at a left vertex. -/
theorem five_six_vertex_cone {A B : Finset (Space 2)} (gp : GeneralPosition (A∪B))
    (ls : A.card=5) (rs : B.card=6) (left : ConvexPosition A) (L : Space 2 →ₗ[ℝ] ℝ)
    (sep : ∀a∈A,∀b∈B,L a<L b) {c : Space 2} (ca : c∈A) (all : AllInVertexCone A B c) :
    (dividedHoles A B).Nonempty := by
  apply mixed_hole_of_cone_refutation gp (Finset.card_pos.mp (by omega)) left L sep ca all
  rw [ls,rs]
  exact ConeCertificate.Proof.refute

end ConvexHoles
