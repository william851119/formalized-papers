import ConvexHoles.SignatureTriangles

namespace RedBlue
open Finset Set
open scoped Classical
noncomputable section

abbrev Point := ConvexHoles.Space 2

/-- The closed hull of the selected vertices contains no other input point. -/
def CleanIn (S A : Finset Point) : Prop :=
  ∀ x ∈ S, x ∈ convexHull ℝ (A : Set Point) → x ∈ A

/-- Red-red-blue triangles with vertices in C. Emptiness is measured in the full input. -/
def triangles (R B : Finset Point) (C : Set Point) : Finset (Finset Point) :=
  ((R ∪ B).powersetCard 3).filter (fun A =>
    (A : Set Point) ⊆ C ∧ (A ∩ R).card = 2 ∧ (A ∩ B).card = 1 ∧ CleanIn (R ∪ B) A)

theorem mem_triangles {R B A : Finset Point} {C : Set Point} :
    A ∈ triangles R B C ↔
      (A ⊆ R ∪ B ∧ A.card = 3) ∧ (A : Set Point) ⊆ C ∧
      (A ∩ R).card = 2 ∧ (A ∩ B).card = 1 ∧ CleanIn (R ∪ B) A := by
  simp only [triangles, mem_filter, mem_powersetCard]

def inRegion (S : Finset Point) (C : Set Point) := S.filter (· ∈ C)

def incident (R B : Finset Point) (C : Set Point) (v : Point) :=
  (triangles R B C).filter (v ∈ ·)

/-- The signed discrepancy used in Lemma 2. -/
def discrepancy (R B : Finset Point) (C : Set Point) : ℤ :=
  ((inRegion R C).card : ℤ) - (inRegion B C).card

theorem triangles_mono (R B : Finset Point) {C D : Set Point} (sub : C ⊆ D) :
    triangles R B C ⊆ triangles R B D := by
  intro A h
  obtain ⟨hA, hC, colors⟩ := mem_triangles.mp h
  exact mem_triangles.mpr ⟨hA, hC.trans sub, colors⟩

theorem clean_of_convex_restriction {S A : Finset Point} {C : Set Point}
    (conv : Convex ℝ C) (inside : (A : Set Point) ⊆ C) (clean : CleanIn (inRegion S C) A) :
    CleanIn S A := by
  intro x hx hull
  exact clean x (mem_filter.mpr ⟨hx, convexHull_min inside conv hull⟩) hull

end
end RedBlue
