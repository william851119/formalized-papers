import ColorfulKK.Basic

namespace ColorfulKK.Graph
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} {r : ℕ} (G : Graph V r)

/-- Every edge is present and distinct unordered edges have distinct colors. -/
def AllColorsDistinct (S : Finset V) : Prop :=
  (∀ u∈S, ∀ v∈S, u≠v → (G.color u v).isSome=true) ∧
  ∀ u∈S, ∀ v∈S, ∀ x∈S, ∀ y∈S, u≠v → x≠y → G.color u v=G.color x y →
    ({u,v} : Finset V) = {x,y}

variable [Fintype V]

def rainbowCliques (d : ℕ) := ((univ : Finset V).powersetCard d).filter G.AllColorsDistinct

theorem mem_rainbowCliques {S : Finset V} {d : ℕ} :
    S ∈ G.rainbowCliques d ↔ S.card=d ∧ G.AllColorsDistinct S := by
  simp [rainbowCliques,mem_powersetCard]

end
end ColorfulKK.Graph
