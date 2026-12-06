import Nikodym.DigitMatching
import Nikodym.Extremal

/-! Transfer explicit products of coordinate sets to the extremal matching function. -/

namespace Nikodym

variable {K R : Type*} [Field K] [Fintype K] [CommRing R]

theorem card_le_productIM {d : ℕ} (P : Set (Point K d)) (hm : IsInducedMatching P)
    (hp : IsProduct K d P) : P.ncard ≤ productIM K d := by
  classical
  simpa only [productIM, if_pos (And.intro hm hp)] using
    (Finset.le_sup (s := (Finset.univ : Finset (Set (Point K d))))
      (f := fun P ↦ if IsInducedMatching P ∧ IsProduct K d P then P.ncard else 0) (Finset.mem_univ P))

theorem digitProduct_le_productIM (red : R →+* K) (X Y : Set R) (k : ℕ)
    (hm : IsInducedMatching (digitProduct red X Y k)) :
    (digitProduct red X Y k).ncard ≤ productIM K (k+1) :=
  card_le_productIM _ hm ⟨_, rfl⟩

/-- Every positive dimension has a singleton product matching; this also handles dimension one. -/
theorem one_le_productIM (K : Type*) [Field K] [Fintype K] (k : ℕ) : 1 ≤ productIM K (k+1) := by
  let P : Set (Point K (k+1)) := {0}
  have hp : IsProduct K (k+1) P := by
    refine ⟨fun _ ↦ {0}, ?_⟩
    ext x
    change x = 0 ↔ ∀ i ∈ Set.univ, x i ∈ ({0} : Set K)
    constructor
    · rintro rfl i _; rfl
    · intro h; exact funext (fun i ↦ h i (Set.mem_univ _))
  have hm : IsInducedMatching P := by
    apply matching_of_slopes P (fun _ _ ↦ 0)
    intro p x _
    exact Subtype.ext ((show x.val = 0 from x.property).trans (show p.val = 0 from p.property).symm)
  simpa [P] using card_le_productIM _ hm hp

end Nikodym
