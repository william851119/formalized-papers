import ConvexHoles.HoleExtension

namespace ConvexHoles
open Finset Set
open scoped Classical
noncomputable section

/-- Retain the vertices of a hole that lie in a convex window. Any other
ambient point in their hull also lies in the window, where it was tested. -/
theorem window_subhole {P D H Q : Finset (Space 2)} {W : Set (Space 2)}
    (convex : Convex ℝ W) (hd : IsHole D H) (sub : Q⊆H) (ambient : Q⊆P)
    (inside : ∀q∈Q,q∈W) (known : ∀x∈P,x∈W → x∈D) : IsHole P Q := by
  have mono := convexHull_mono (𝕜:=ℝ) (Finset.coe_subset.mpr sub)
  have window : convexHull ℝ (Q : Set _) ⊆ W := convexHull_min inside convex
  refine ⟨ambient,fun x hx => inter_extremePoints_subset_extremePoints_of_subset mono
    ⟨subset_convexHull ℝ _ hx,hd.2.1 x (sub hx)⟩,Set.disjoint_left.mpr ?_⟩
  intro x xp xin
  exact Set.disjoint_left.mp hd.2.2 (known x xp (window (interior_subset xin))) (interior_mono mono xin)

/-- A five-hole certified in a convex window augmented by one outside test
point transfers to the full configuration when the four retained vertices
include both colors. This is the extension step of Observation 6. -/
theorem window_test_point_hole {A B D H : Finset (Space 2)} {W : Set (Space 2)} {z : Space 2}
    (gp : GeneralPosition (A∪B)) (convex : Convex ℝ W)
    (known : ∀x∈A∪B,x∈W → x∈D) (ambient : D⊆A∪B) (window : ∀x∈D,x≠z → x∈W)
    (hole : H∈holes D 5) (both : ((H.erase z)∩A).Nonempty ∧ ((H.erase z)∩B).Nonempty) :
    (dividedHoles A B).Nonempty := by
  obtain ⟨size,hH⟩ := mem_holes.mp hole
  have hp : H ⊆ A∪B := hH.1.trans ambient
  by_cases zh : z∈H
  · have klein := window_subhole convex hH (erase_subset z H) ((erase_subset z H).trans hp)
      (fun x hx => window x (hH.1 (mem_erase.mp hx).2) (mem_erase.mp hx).1) known
    have four : (H.erase z).card=4 := by rw [card_erase_of_mem zh,size]
    apply divided_pentagon_of_convex_extension gp (mem_holes.mpr ⟨four,klein⟩) both (hp zh) (by simp)
    simpa [insert_erase zh] using hH.2.1
  · have real := window_subhole convex hH (Finset.Subset.rfl) hp
      (fun x hx => window x (hH.1 hx) (fun eq => zh (eq ▸ hx))) known
    rw [erase_eq_of_notMem zh] at both
    exact ⟨H,mem_filter.mpr ⟨mem_holes.mpr ⟨size,real⟩,both⟩⟩

end
end ConvexHoles
