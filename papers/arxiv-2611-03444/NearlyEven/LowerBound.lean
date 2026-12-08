import EvenDegeneracy.Random.LowerTheorem

namespace NearlyEven
open Filter Real EvenDegeneracy EvenDegeneracy.Random
open scoped Classical

/-- The Janzer–Yip obstruction in the introduction, with an explicit
finite-size bound from the shared parity-completion proof. -/
theorem lower_obstruction {p : ℝ} (hp : 0<p) (hq : p<1) (n : ℕ) (hn : 5≤n) :
    (min p (1-p))^(2*n) ≤ prob (graphLaw (Fin n) p hp.le hq.le) (fun G=>¬EvenDegenerate G) :=
  Obstruction.lower_failure hp hq n hn

theorem exponential_lower {p : ℝ} (hp : 0<p) (hq : p<1) :
    ∃ c : ℝ,0<c ∧ ∀ᶠ n : ℕ in atTop,exp (-c*n) ≤
      prob (graphLaw (Fin n) p hp.le hq.le) (fun G=>¬EvenDegenerate G) :=
  Obstruction.exponential_lower hp hq

end NearlyEven
