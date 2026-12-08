import HypergraphJoints.Frames

namespace HypergraphJoints.Frames
open Finset Module
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] {d : ℕ}

private theorem coord_inf (s t : Finset (Fin d)) :
    coordinateFlat K (s∪t) = coordinateFlat K s ⊓ coordinateFlat K t := by
  ext x
  change (∀ j ∈ s ∪ t, x j = 0) ↔ (∀ j ∈ s, x j = 0) ∧ (∀ j ∈ t, x j = 0)
  simp [or_imp,forall_and]

def cycleBlock (i : Fin 5) : Finset (Fin 5) := {i+2,i+3,i+4}

private theorem inter_coords : ∀ i : Fin 5,
    (cycleBlock i)ᶜ ∪ (cycleBlock (i+2))ᶜ = ({i+4} : Finset (Fin 5))ᶜ := by decide

/-- Example 1.11. The opposite pair meets in a line, the five line directions are
independent, and the intervening flat contains that line. -/
theorem example1_11 (F : Fin 5 → AffineSubspace K (Space K 5)) (p : Space K 5)
    (three : ∀ i, finrank K (F i).direction = 3) :
    HasChart cycleBlock F p ↔ (∀ i, p ∈ F i) ∧
      (∀ i, finrank K (F i ⊓ F (i+2)).direction = 1 ∧ F i ⊓ F (i+2) ≤ F (i+1)) ∧
      ∃ v : Fin 5 → Space K 5, LinearIndependent K v ∧ ∀ i, v (i+4) ∈ (F i ⊓ F (i+2)).direction := by
  have sizes : ∀ i : Fin 5, (cycleBlock i).card = 3 := by decide
  have dims (i) := (three i).trans (sizes i).symm
  constructor
  · intro chart
    obtain ⟨points,v,ind,inside⟩ := (chart_iff _ _ _ dims).mp chart
    obtain ⟨A,_,flats⟩ := chart
    have line (i : Fin 5) : F i ⊓ F (i+2) = (coordinateFlat K ({i+4} : Finset (Fin 5))ᶜ).map A.toAffineMap := by
      rw [flats i,flats (i+2),←AffineSubspace.map_inf_eq _ A.injective,←coord_inf,inter_coords]
    refine ⟨points,fun i => ⟨?_,?_⟩,v,ind,fun i => ?_⟩
    · rw [line,AffineSubspace.map_direction,Submodule.toAffineSubspace_direction]
      apply (LinearEquiv.finrank_map_eq A.linear _).trans
      simp [coordinate_finrank,card_compl]
    · rw [line,flats]
      apply AffineSubspace.map_mono
      intro x hx j hj
      apply hx j
      apply mem_compl.mpr
      have inside' : ∀ i : Fin 5, i+4 ∈ cycleBlock (i+1) := by decide
      intro he
      rw [mem_singleton.mp he] at hj
      exact (mem_compl.mp hj) (inside' i)
    · rw [AffineSubspace.direction_inf_of_mem (points i) (points (i+2))]
      have both : ∀ i : Fin 5, i+4 ∈ cycleBlock i ∧ i+4 ∈ cycleBlock (i+2) := by decide
      exact ⟨inside i _ (both i).1,inside (i+2) _ (both i).2⟩
  · rintro ⟨points,lines,v,ind,dirs⟩
    apply (chart_iff _ _ _ dims).mpr
    refine ⟨points,v,ind,fun i j hj => ?_⟩
    have recover : ∀ i j : Fin 5, j ∈ cycleBlock i →
        ∃ t, j = t+4 ∧ (i = t ∨ i = t+1 ∨ i = t+2) := by decide
    obtain ⟨t,rfl,eq⟩ := recover i j hj
    rcases eq with first|middle|last
    · rw [first]
      exact (AffineSubspace.direction_le (show F t ⊓ F (t+2) ≤ F t from inf_le_left)) (dirs t)
    · rw [middle]
      exact (AffineSubspace.direction_le (lines t).2) (dirs t)
    · rw [last]
      exact (AffineSubspace.direction_le (show F t ⊓ F (t+2) ≤ F (t+2) from inf_le_right)) (dirs t)

end
end HypergraphJoints.Frames
