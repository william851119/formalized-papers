import RedBlue.Questions
import RedBlue.Main
import RedBlue.Monochrome

namespace RedBlue
open Finset ConvexHoles
open scoped Classical
noncomputable section

theorem balancedMinimum_le {count : Finset Point → Finset Point → ℕ} {n : ℕ}
    {R B : Finset Point} (red : R.card = n) (blue : B.card = n) (dis : Disjoint R B)
    (gp : GeneralPosition (R ∪ B)) : balancedMinimum count n ≤ count R B := by
  exact Nat.sInf_le ⟨R, B, red, blue, dis, gp, rfl⟩

/-- Theorem 1 in the balanced setting of Question 2. -/
theorem leastRedRedBlue_lower {n : ℕ} (five : 5 ≤ n) :
    (n : ℝ) * Real.sqrt n ≤ 72 * (leastRedRedBlue n : ℝ) := by
  let counts : Set ℕ := {k | ∃ R B : Finset Point, R.card = n ∧ B.card = n ∧
    Disjoint R B ∧ GeneralPosition (R ∪ B) ∧ (triangles R B Set.univ).card = k}
  obtain ⟨R, B, red, blue, dis, gp, _⟩ := Monochrome.no_empty_red_triangle n
  have nonempty : counts.Nonempty :=
    ⟨_, R, B, red, blue, dis, gp, rfl⟩
  obtain ⟨U, V, hu, hv, apart, position, attains⟩ :
      ∃ U V : Finset Point, U.card = n ∧ V.card = n ∧ Disjoint U V ∧
        GeneralPosition (U ∪ V) ∧ (triangles U V Set.univ).card = leastRedRedBlue n :=
    Nat.sInf_mem nonempty
  simpa only [hu, attains] using theorem_one_explicit apart position (hu.trans hv.symm).le (hu ▸ five)

end
end RedBlue
