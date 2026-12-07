import RedBlue.Sectors
import RedBlue.SectorsAtRed

namespace RedBlue
open Finset Set ConvexHoles
open scoped Classical
noncomputable section

/-- Lemma 2. Every convex region contributes at least its number of blue
points times its signed discrepancy. -/
theorem lemma_two {R B : Finset Point} (dis : Disjoint R B) (gp : GeneralPosition (R∪B))
    {C : Set Point} (conv : Convex ℝ C) :
    ((inRegion B C).card : ℤ) * discrepancy R B C ≤ (triangles R B C).card := by
  apply count_at_blue_vertices
  intro b hb
  have := blue_pivot_bound dis gp conv hb
  omega

def sectorCounts {R B : Finset Point} (gp : GeneralPosition (R∪B)) : Finset ℕ :=
  R.attach.image (fun r => blueSectorCount gp r.val r.property)

theorem sectorCounts_nonempty {R B : Finset Point} (gp : GeneralPosition (R∪B)) (h : R.Nonempty) :
    (sectorCounts gp).Nonempty := by
  obtain ⟨r,hr⟩ := h
  exact ⟨_,mem_image_of_mem _ (mem_attach R ⟨r,hr⟩)⟩

/-- The paper's p is the minimum number of occupied blue sectors at a red apex. -/
def minBlueSectors {R B : Finset Point} (gp : GeneralPosition (R∪B)) (h : R.Nonempty) :=
  (sectorCounts gp).min' (sectorCounts_nonempty gp h)

theorem minBlueSectors_le {R B : Finset Point} (gp : GeneralPosition (R∪B)) {r : Point} (hr : r∈R) :
    minBlueSectors gp ⟨r,hr⟩ ≤ blueSectorCount gp r hr := by
  exact min'_le _ _ (mem_image_of_mem _ (mem_attach R ⟨r,hr⟩))

theorem minBlueSectors_attained {R B : Finset Point} (gp : GeneralPosition (R∪B)) (h : R.Nonempty) :
    ∃ r, ∃ hr : r∈R, blueSectorCount gp r hr = minBlueSectors gp h := by
  have atMin : minBlueSectors gp h ∈ sectorCounts gp := min'_mem ..
  obtain ⟨r,_,eq⟩ := mem_image.mp atMin
  exact ⟨r,r.property,eq⟩

/-- Lemma 3. Each occupied sector contributes an empty triangle at its
red apex, and each triangle has two red vertices. -/
theorem lemma_three {R B : Finset Point} (dis : Disjoint R B) (gp : GeneralPosition (R∪B))
    (h : R.Nonempty) :
    R.card * minBlueSectors gp h ≤ (triangles R B univ).card * 2 := by
  apply count_at_red_vertices
  intro r hr
  exact (minBlueSectors_le gp hr).trans (red_pivot_bound gp dis hr)

end
end RedBlue
