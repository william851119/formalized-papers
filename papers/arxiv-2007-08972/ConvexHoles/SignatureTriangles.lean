import ConvexHoles.SignaturePackets
import ConvexHoles.PerspectiveHull
import Mathlib.Analysis.Convex.Combination

namespace ConvexHoles
open Finset Set
open scoped Classical
noncomputable section

/-- The oriented area is affine in its third argument. -/
def orientationHeight (a b : Space 2) : Space 2 →ᵃ[ℝ] ℝ :=
  let L : Space 2 →ₗ[ℝ] ℝ := (b 0-a 0) • (EuclideanSpace.proj 1).toLinearMap -
    (b 1-a 1) • (EuclideanSpace.proj 0).toLinearMap
  L.toAffineMap - AffineMap.const ℝ _ (L a)

@[simp] theorem orientationHeight_apply (a b x : Space 2) : orientationHeight a b x=planarOrientation a b x := by
  change (b 0-a 0)*x 1-(b 1-a 1)*x 0-((b 0-a 0)*a 1-(b 1-a 1)*a 0)=_
  unfold planarOrientation
  ring

@[simp] theorem orientation_left (a b : Space 2) : planarOrientation a b a=0 := by simp [planarOrientation]
@[simp] theorem orientation_right (a b : Space 2) : planarOrientation a b b=0 := by unfold planarOrientation; ring

theorem hull_on_left {S : Set (Space 2)} {a b : Space 2}
    (nonneg : ∀x∈S,0≤planarOrientation a b x) {p : Space 2} (mem : p∈convexHull ℝ S) :
    0≤planarOrientation a b p := by
  have incl : S ⊆ orientationHeight a b ⁻¹' Ici 0 := by
    intro x hx
    change 0≤orientationHeight a b x
    simpa using nonneg x hx
  have ans : 0≤orientationHeight a b p := convexHull_min incl (Convex.affine_preimage _ (convex_Ici _)) mem
  simpa using ans

/-- Exact geometric interpretation of the three weak orientation tests for
membership in a Counterclockwise triangle, including its edges. -/
theorem mem_triangle_iff_sides {a b c p : Space 2} (ori : 0<planarOrientation a b c) :
    p∈convexHull ℝ ({a,b,c} : Set (Space 2)) ↔
    0≤planarOrientation a b p ∧ 0≤planarOrientation b c p ∧ 0≤planarOrientation c a p := by
  have o₂ : 0<planarOrientation b c a := orientation_cyclic a b c ▸ ori
  have o₃ : 0<planarOrientation c a b := orientation_cyclic b c a ▸ o₂
  constructor
  · intro mem
    refine ⟨hull_on_left ?_ mem,hull_on_left ?_ mem,hull_on_left ?_ mem⟩ <;>
      intro x hx <;> simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx <;>
      rcases hx with rfl|rfl|rfl <;> simp [ori.le,o₂.le,o₃.le]
  · rintro ⟨ab,bc,ca⟩
    let w : Fin 3→ℝ := ![planarOrientation b c p/planarOrientation a b c,
      planarOrientation c a p/planarOrientation a b c,planarOrientation a b p/planarOrientation a b c]
    let Z : Fin 3→Space 2 := ![a,b,c]
    have pos (i : Fin 3) : 0≤w i := by fin_cases i <;> dsimp [w] <;> positivity
    have ws : ∑ i,w i=1 := by
      simp [Fin.sum_univ_three,w]
      field_simp [ori.ne']
      unfold planarOrientation
      ring
    have es : ∑ i,w i • Z i=p := by
      rw [Fin.sum_univ_three]
      ext k
      change planarOrientation b c p/planarOrientation a b c*a k+
        planarOrientation c a p/planarOrientation a b c*b k+
        planarOrientation a b p/planarOrientation a b c*c k=p k
      field_simp [ori.ne']
      have options : k=0 ∨ k=1 := by
        fin_cases k <;> decide
      rcases options with rfl|rfl <;> unfold planarOrientation <;> ring
    rw [←es]
    apply (convex_convexHull ℝ _).sum_mem (fun i _ => pos i) ws
    intro i _
    apply subset_convexHull
    fin_cases i <;> simp [Z]

/-- A positive orientation witness for a point to lie in the convex hull of
the other vertices excludes convex position. -/
theorem not_convex_of_triangle {A : Finset (Space 2)} {a b c p : Space 2} (pa : p∈A)
    (av : a∈A.erase p) (bv : b∈A.erase p) (cv : c∈A.erase p) (ori : 0<planarOrientation a b c)
    (ab : 0≤planarOrientation a b p) (bc : 0≤planarOrientation b c p) (ca : 0≤planarOrientation c a p) :
    ¬ConvexPosition A := by
  intro con
  have sub : ({a,b,c}:Set _)⊆(A.erase p:Set _) := by
    intro x hx
    rcases hx with rfl|rfl|rfl <;> assumption
  have hp := convexHull_mono (𝕜:=ℝ) sub ((mem_triangle_iff_sides ori).mpr ⟨ab,bc,ca⟩)
  exact (extreme_iff_not_in_erase pa).mp (con p pa) hp

end
end ConvexHoles
