import NearlyEven.Recursion
import NearlyEven.BaseExistence
import NearlyEven.GraphUpper

namespace NearlyEven
open EvenDegeneracy EvenDegeneracy.Random Filter Real
open scoped Topology

/-- Theorem 1.1. For every fixed edge probability strictly between zero and one,
the failure probability in the binomial random graph is exponentially small
on the scale n / log log n. -/
theorem theorem1_1 {p : ℝ} (hp : 0<p) (hq : p<1) :
    ∃c : ℝ,0<c ∧ ∀ᶠ n : ℕ in atTop,
      prob (graphLaw (Fin n) p hp.le hq.le) (fun G=>¬EvenDegenerate G)
        ≤ exp (-(c*(n:ℝ)/log (log n))) :=
  graph_upper_of_recursion hp hq (lemma2_2 hp hq) (lemma2_3 hp hq)

end NearlyEven
