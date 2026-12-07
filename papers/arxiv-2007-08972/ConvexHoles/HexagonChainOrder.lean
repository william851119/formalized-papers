import Mathlib.Data.Real.Basic

namespace ConvexHoles.Hexagon

/-- View a run from a retained outer vertex. In slope order its omission
from each aperture says that a base pair cannot bracket its apex in
decreasing order. At an interior apex, the four neighboring vertices
cannot all lie above it or all lie below it. Any decreasing edge would
therefore propagate to one of the two ends. -/
theorem chain_increasing {n : ℕ} (B P : ℕ→ℝ)
    (apart : ∀ i, i + 1 < n → P i ≠ P (i+1))
    (miss : ∀ i, 0 < i → i+1 < n → B i < P i ∨ P i < B (i+1))
    (noPeak : ∀ i, 0 < i → i+1 < n → B i < P i → B (i+1) < P i → P (i+1) < P i → P i < P (i-1))
    (noValley : ∀ i, 0 < i → i+1 < n → P i < B i → P i < B (i+1) → P i < P (i-1) → P (i+1) < P i)
    (first : 1<n → P 1<P 0 → B 1<P 0 → False)
    (last : ∀i,i+2=n → P (i+1)<P i → P (i+1)<B (i+1) → False) :
    ∀i,i+1<n → P i<P (i+1) := by
  have left (i : ℕ) : i+1<n → P (i+1)<P i → B (i+1)<P i → False := by
    induction i with
    | zero => exact first
    | succ k ih =>
      intro small drop front
      have back := (miss (k+1) (by omega) small).resolve_right front.asymm
      have prev := noPeak (k+1) (by omega) small back front drop
      simp only [Nat.add_sub_cancel] at prev
      exact ih (by omega) prev (back.trans prev)
  have right (k i : ℕ) : k+i+2=n → P (i+1)<P i → P (i+1)<B (i+1) → False := by
    induction k generalizing i with
    | zero => intro eq; exact last i (by omega)
    | succ k ih =>
      intro eq drop back
      have small : i+1+1<n := by omega
      have front := (miss (i+1) (by omega) small).resolve_left back.asymm
      have after := noValley (i+1) (by omega) small back front (by simpa using drop)
      exact ih (i+1) (by omega) after (after.trans front)
  intro i hi
  by_contra bad
  have down := lt_of_le_of_ne (le_of_not_gt bad) (apart i hi).symm
  rcases lt_or_ge (B (i+1)) (P i) with low|high
  · exact left i hi down low
  · exact right (n-(i+2)) i (by omega) down (down.trans_le high)

end ConvexHoles.Hexagon
