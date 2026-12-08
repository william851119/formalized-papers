import BrownErdosSos.TripleLimit

namespace BrownErdosSos.Triple
open Filter
open scoped Topology
noncomputable section

/-- The part of the finite seed-packing theorem needed for triple systems. -/
def SeedTransfer (k : ℕ) : Prop := ∀(V : Type) [Fintype V] (S : Seed V 3 2),
    StrictFree S.E (3-2) 2 k→GirthAbove S (k/2)→
    ∀ε : ℝ,0<ε→∀ᶠ n : ℕ in atTop,(1-ε)*S.ratio*(n.choose 2:ℝ)≤xi 3 2 k n

theorem seed_bounds {k : ℕ} (transfer : SeedTransfer k) :
    SeedBound k (liminf (strictDensity 3 2 k) atTop) ∧
    SeedBound k (liminf (density 3 2 k) atTop) := by
  have bound (V : Type) [Fintype V] (S : Seed V 3 2) (strict : StrictFree S.E (3-2) 2 k)
      (girth : GirthAbove S (k/2)) := packing_liminf (by decide : 2≤3) (transfer V S strict girth)
  constructor <;> intro V _ S strict girth
  · simpa using (bound V S strict girth).1
  · simpa using (bound V S strict girth).1.trans (bound V S strict girth).2

theorem theorem1_2_of_packing {k : ℕ} (large : 4≤k) (even : Even k) (packing : SeedTransfer k) :
    (1:ℝ)/6<liminf (strictDensity 3 2 k) atTop ∧
    Tendsto (density 3 2 k) atTop (𝓝 (liminf (density 3 2 k) atTop)) ∧
    (1:ℝ)/6<liminf (density 3 2 k) atTop :=
  ⟨strict_lower large even (seed_bounds packing).1,ordinary_limit_of_seed_bound large even (seed_bounds packing).2⟩

end
end BrownErdosSos.Triple
