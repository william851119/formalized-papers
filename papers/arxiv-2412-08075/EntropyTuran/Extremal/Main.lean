import EntropyTuran.Extremal.AsymptoticBound
import EntropyTuran.Extremal.Jump

namespace EntropyTuran.Extremal
open CliquePowers Filter
open scoped Topology

/-- Theorem 1.5. All k-uniform forbidden patterns may be specified simultaneously,
including an infinite collection of finite graphs. The displayed liminf is a
limit by `extremalDensity_tendsto`. -/
theorem theorem1_5 (F : Family) (k : ℕ) (uniform : ∀n A,F n A → Uniform A k) :
    turanDensity F k = blowupSup F k := (extremalDensity_tendsto F k uniform).liminf_eq

/-- The first gap in the set of Turán densities, immediately after Theorem 1.5. -/
theorem turanDensity_gap (F : Family) (k : ℕ) (pos : 0<k) (uniform : ∀n A,F n A → Uniform A k) :
    turanDensity F k=0 ∨ (k.factorial:ℝ)/(k:ℝ)^k≤turanDensity F k := by
  rw [theorem1_5 F k uniform]
  exact blowupSup_gap F k pos

end EntropyTuran.Extremal
