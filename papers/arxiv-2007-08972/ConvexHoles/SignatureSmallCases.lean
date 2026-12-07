import ConvexHoles.SignatureWedgeBounds

namespace ConvexHoles
open Finset
open scoped Classical
noncomputable section

/-- The angular conclusion of the small-case lemmas for a fixed split.
The final argument, when required, excludes right points in the reflex wedge. -/
def WedgeConclusion (A B : Finset (Space 2)) (oneSector : Bool) : Prop :=
  ∀ c ∈ A, ∀ u ∈ A, ∀ v ∈ A, c ≠ u → c ≠ v → u ≠ v →
    (∀ p ∈ A, p ∈ planarWedge c u v → p = c ∨ p = u ∨ p = v) →
    (oneSector = true → AllInVertexCone A B c) →
    (B.filter (· ∈ planarWedge c u v)).card ≤ 2

private theorem small_case_wedges (A B : Finset (Space 2)) (gp : GeneralPosition (A ∪ B))
    {l r : ℕ} (ha : A.card = l) (hb : B.card = r) (pos : 0 < r)
    (convexLeft oneSector : Bool) (finite : FiniteWedgeBound l r convexLeft oneSector)
    (convex : convexLeft = true → ConvexPosition A)
    (L : Space 2 →ₗ[ℝ] ℝ) (sep : ∀ a ∈ A, ∀ b ∈ B, L a < L b)
    (none : ¬(dividedHoles A B).Nonempty) : WedgeConclusion A B oneSector := by
  have nb : B.Nonempty := Finset.card_pos.mp (hb ▸ pos)
  exact fun c hc u hu v hv =>
    geometric_wedge_from_finite A B gp convexLeft oneSector (ha ▸ hb ▸ finite)
      convex nb L sep none c u v hc hu hv

/-- Lemma 15, reduced to its three finite signature decisions. -/
theorem abh_fifteen_of_certificates
    (four : FiniteWedgeBound 5 4 true false) (five : FiniteWedgeBound 5 5 true false)
    (six : FiniteWedgeBound 5 6 true false) (A B : Finset (Space 2))
    (gp : GeneralPosition (A ∪ B)) (ha : A.card = 5) (lo : 4 ≤ B.card) (hi : B.card ≤ 6)
    (convex : ConvexPosition A) (L : Space 2 →ₗ[ℝ] ℝ)
    (sep : ∀ a ∈ A, ∀ b ∈ B, L a < L b) (none : ¬(dividedHoles A B).Nonempty) :
    WedgeConclusion A B false := by
  have cases : B.card = 4 ∨ B.card = 5 ∨ B.card = 6 := by omega
  rcases cases with hb|hb|hb
  · exact small_case_wedges A B gp ha hb (by decide) true false four (fun _ => convex) L sep none
  · exact small_case_wedges A B gp ha hb (by decide) true false five (fun _ => convex) L sep none
  · exact small_case_wedges A B gp ha hb (by decide) true false six (fun _ => convex) L sep none

/-- Lemma 16, reduced to the six-versus-five finite signature decision. -/
theorem abh_sixteen_of_certificate (finite : FiniteWedgeBound 6 5 false false)
    (A B : Finset (Space 2)) (gp : GeneralPosition (A ∪ B)) (ha : A.card = 6) (hb : B.card = 5)
    (L : Space 2 →ₗ[ℝ] ℝ) (sep : ∀ a ∈ A, ∀ b ∈ B, L a < L b)
    (none : ¬(dividedHoles A B).Nonempty) : WedgeConclusion A B false :=
  small_case_wedges A B gp ha hb (by decide) false false finite (by simp) L sep none

/-- Lemma 17, reduced to its two finite signature decisions. -/
theorem abh_seventeen_of_certificates (five : FiniteWedgeBound 5 4 true true)
    (six : FiniteWedgeBound 6 4 true true) (A B : Finset (Space 2))
    (gp : GeneralPosition (A ∪ B)) (lo : 5 ≤ A.card) (hi : A.card ≤ 6) (hb : B.card = 4)
    (convex : ConvexPosition A) (L : Space 2 →ₗ[ℝ] ℝ)
    (sep : ∀ a ∈ A, ∀ b ∈ B, L a < L b) (none : ¬(dividedHoles A B).Nonempty) :
    WedgeConclusion A B true := by
  have cases : A.card = 5 ∨ A.card = 6 := by omega
  rcases cases with ha|ha
  · exact small_case_wedges A B gp ha hb (by decide) true true five (fun _ => convex) L sep none
  · exact small_case_wedges A B gp ha hb (by decide) true true six (fun _ => convex) L sep none

end
end ConvexHoles
