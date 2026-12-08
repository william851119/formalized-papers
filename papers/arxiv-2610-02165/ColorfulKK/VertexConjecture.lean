import ColorfulKK.IteratedPlanes

namespace ColorfulKK

/-- Conjecture 7.2, counting rainbow triangles with a given number of vertices. -/
def conjecture7_2 : Prop := ∀ (r : ℕ), 3≤r → ∀ (n : ℕ) (G : Graph (Fin n) r),
  ((G.cliques 3).card:ℝ) ≤ (((r:ℝ)-1)*(r-2)/(r^2-2*r+2))*((n:ℝ)^3/6)

end ColorfulKK
