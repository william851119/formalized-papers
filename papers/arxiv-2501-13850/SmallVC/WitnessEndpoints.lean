import SmallVC.FullWitness
import SmallVC.KatonaCircle

namespace SmallVC
open Finset

/-- The two unconditional cases of Theorem 1.6. The empty-witness case is
the Erdős–Ko–Rado theorem, and a full-size witness is covered by Theorem 5.1. -/
theorem theorem1_6_endpoints {n d s : ℕ} {F : Finset (Finset (Fin n))}
    (hn : 2*(d+1) ≤ n) (un : Uniform F (d+1)) (wit : UniformWitness F s)
    (edge : s=0 ∨ s=d) : F.card ≤ (n-1).choose d := by
  rcases edge with zero|full
  · subst s
    have intersecting : ∀ A ∈ F, ∀ X ∈ F, (A ∩ X).Nonempty := by
      intro A ha X hx
      obtain ⟨W,miss,sz⟩ := wit A ha
      rw [card_eq_zero.mp sz] at miss
      exact nonempty_iff_ne_empty.mpr (miss.2 X hx)
    letI : NeZero (Fintype.card (Fin n)) := ⟨by rw [Fintype.card_fin]; omega⟩
    simpa using Katona.intersecting_bound un intersecting (by simpa using hn)
  · subst s
    simpa using (theorem5_1 (by simpa using (show d+1≤n by omega)) un wit).1

end SmallVC
