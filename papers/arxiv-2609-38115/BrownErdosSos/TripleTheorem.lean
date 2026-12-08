import BrownErdosSos.TripleTransfer
import BrownErdosSos.PackingLower

namespace BrownErdosSos
open Filter
open scoped Topology

/-- The recursive triple-system seed gives a strict improvement on 1/6 for
every even k≥4. The ordinary normalized extremal function has a limit. -/
theorem theorem1_2 {k : ℕ} (large : 4≤k) (even : Even k) :
    (1:ℝ)/6<liminf (strictDensity 3 2 k) atTop ∧
    Tendsto (density 3 2 k) atTop (𝓝 (liminf (density 3 2 k) atTop)) ∧
    (1:ℝ)/6<liminf (density 3 2 k) atTop :=
  Triple.theorem1_2_of_packing large even
    (fun _ _ S=>Packing.packing_lower S (by decide) (by decide) (by omega))

end BrownErdosSos
