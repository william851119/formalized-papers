import ConvexHoles.PerspectiveLift
import ConvexHoles.HoleCount

namespace ConvexHoles
open Finset
open scoped Classical
noncomputable section
variable {d : ℕ}

/-- Summing marked-hole counts over all pivots counts every l-hole exactly l times. -/
theorem sum_marked_holes (V : Finset (Space d)) (l : ℕ) :
    ∑ p∈V, ((holes V l).filter (fun A => p∈A)).card = l*(holes V l).card := by
  calc
    _ = ∑ A∈holes V l, (V.filter fun p => p∈A).card := by
      simp only [Finset.card_filter]
      rw [sum_comm]
    _ = ∑ _A∈holes V l, l := by
      apply sum_congr rfl
      intro A hA
      obtain ⟨size,sub,_,_⟩ := mem_holes.mp hA
      rw [show V.filter (fun p => p∈A)=A by ext x; exact ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨sub h,h⟩⟩]
      exact size
    _ = _ := by simp [Nat.mul_comm]

/-- Lower bound on the number of holes through an individual pivot. -/
theorem marked_holes_of_chart {V : Finset (Space (d+1))} {p : Space (d+1)} (pv : p∈V)
    (φ : Space (d+1) ≃ᵃ[ℝ] (Space d × ℝ)) (pivot : φ p=0)
    (large : V.card/2 ≤ (positiveSide φ V).card)
    (inj : Set.InjOn (perspective ∘ φ) (positiveSide φ V : Set _))
    (gp : GeneralPosition ((positiveSide φ V).image (perspective ∘ φ))) (l : ℕ) :
    leastHoleCount d l (V.card/2) ≤ ((holes V (l+1)).filter fun A => p∈A).card := by
  let S := positiveSide φ V
  let g := perspective ∘ φ
  have level : V.card/2≤(S.image g).card := by rw [card_image_of_injOn inj]; exact large
  apply (leastHoleCount_le_of_le l gp level).trans
  have projectBack {A : Finset (Space d)} (sub : A⊆S.image g) :
      (rayVertices φ V A).image g=A := by
    ext a
    constructor
    · rintro ha
      obtain ⟨x,mem,rfl⟩ := mem_image.mp ha
      exact ((mem_rayVertices φ).mp mem).2.2
    · intro ha
      obtain ⟨x,hx,rfl⟩ := mem_image.mp (sub ha)
      exact mem_image_of_mem _ (mem_filter.mpr ⟨hx,ha⟩)
  have dis (A : Finset (Space d)) : p∉rayVertices φ V A := by
    intro h
    have := ((mem_rayVertices φ).mp h).2.1
    rw [pivot] at this
    exact lt_irrefl _ this
  apply card_le_card_of_injOn (fun A => insert p (rayVertices φ V A))
  · intro A ha
    obtain ⟨sz,hole⟩ := mem_holes.mp ha
    have same : (rayVertices φ V A).card=A.card := by
      calc
        _ = ((rayVertices φ V A).image g).card := (card_image_of_injOn (inj.mono (filter_subset ..))).symm
        _ = _ := congrArg Finset.card (projectBack hole.1)
    refine mem_filter.mpr ⟨mem_holes.mpr ⟨?_,lift_projected_hole φ pv pivot inj hole⟩,mem_insert_self ..⟩
    rw [card_insert_of_notMem (dis _),same,sz]
  · intro A ha B hb eq
    have e := congrArg (fun T : Finset (Space (d+1)) => (T.erase p).image g) eq
    simpa only [erase_insert (dis _),projectBack (mem_holes.mp ha).2.1,
      projectBack (mem_holes.mp hb).2.1] using e

/-- The numerical §3 recurrence follows by summing the lower bound at every marked point. -/
theorem recurrence_from_marked {n l : ℕ}
    (each : ∀ V : Finset (Space (d+1)), GeneralPosition V → ∀ p∈V,
      leastHoleCount d l (V.card/2) ≤ ((holes V (l+1)).filter fun A => p∈A).card) :
    (n+1)*leastHoleCount d l ((n+1)/2) ≤ (l+1)*leastHoleCount (d+1) (l+1) (n+1) := by
  obtain ⟨V,size,gp,hf⟩ := leastHoleCount_attained (d:=d+1) (by omega) (l+1) (n+1)
  rw [←hf,←sum_marked_holes]
  have h := sum_le_sum fun p hp => each V gp p hp
  simpa [size] using h

end
end ConvexHoles
