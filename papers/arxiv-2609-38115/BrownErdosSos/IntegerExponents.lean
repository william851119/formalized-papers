import BrownErdosSos.PackingLower
import BrownErdosSos.FriendlySeeds
import BrownErdosSos.DensityAssembly

namespace BrownErdosSos
open Filter
open scoped Topology
noncomputable section
variable {r t k : ℕ}

/-- Lemma 3.5 specializes the transfer to a friendly seed and an odd number of edges. -/
theorem lemma3_5 {V : Type*} [Fintype V] (S : Seed V r t) (ht : 2≤t) (tr : t<r)
    (hk : 3≤k) (odd : Odd k) (seed : Friendly S k k) :
    S.ratio/(t.factorial:ℝ)≤liminf (strictDensity r t k) atTop ∧
    liminf (strictDensity r t k) atTop≤liminf (density r t k) atTop :=
  Packing.lemma3_4 S ht tr (by omega) (seed.strictFree hk odd)
    ((seed.mono (a':=k) le_rfl (show k/2≤k from Nat.div_le_self ..)).girth)

/-- Theorem 3.6. The strict extremum achieves the odd lower coefficient asymptotically. -/
theorem theorem3_6 (ht : 2≤t) (tr : t<r) (hk : 3≤k) (odd : Odd k) :
    (2:ℝ)/((t.factorial:ℝ)*(2*(r.choose t:ℝ)-1))≤liminf (strictDensity r t k) atTop := by
  have bound := approximate_friendly_lower (proposition3_7 ht tr k k)
    (fun _ _ S h=>(lemma3_5 S ht tr hk odd h).1)
  simpa only [div_div,mul_comm (2*(r.choose t:ℝ)-1) (t.factorial:ℝ)] using bound

/-- Theorem 1.1 gives ordinary limits of the extremal numbers divided by nᵗ. -/
theorem theorem1_1 (ht : 2≤t) (tr : t<r) (hk : 2≤k) :
    (Odd k → Tendsto (density r t k) atTop (𝓝 ((2:ℝ)/((t.factorial:ℝ)*(2*(r.choose t:ℝ)-1))))) ∧
    (Even k → 4≤r → Tendsto (density r t k) atTop (𝓝 ((1:ℝ)/((t.factorial:ℝ)*(r.choose t:ℝ))))) := by
  constructor
  · intro odd
    have three : 3≤k := by obtain ⟨j,h⟩ := odd; omega
    exact density_converges tr.le (theorem3_6 ht tr three odd) (odd_limsup ht tr hk)
  · intro even four
    exact density_converges tr.le (Packing.equation3 ht tr hk) (even_limsup ht tr four hk even)

end
end BrownErdosSos
