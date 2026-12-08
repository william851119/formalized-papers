import BrownErdosSos.PackingPruningTheorem
import BrownErdosSos.PackingCoverage
import BrownErdosSos.Densities

namespace BrownErdosSos.Packing
open Finset Filter
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] {r t k : ℕ}

/-- The finite seed packing used to deduce Lemma 3.4. -/
theorem packing_lower (S : Seed V r t) (ht : 2≤t) (tr : t<r) (hk : 2≤k)
    (strict : StrictFree S.E (r-t) t k) (girth : GirthAbove S (k/2)) (ε : ℝ) (pos : 0<ε) :
    ∀ᶠ n : ℕ in atTop,(1-ε)*S.ratio*(n.choose t:ℝ)≤xi r t k n :=
  lower_of_supply S tr.le (by omega) hk strict pos (pruned_supply S ht tr hk strict girth _
    (lt_min (by positivity) (by norm_num)) (lt_of_le_of_lt (min_le_right ..) (by norm_num)))

theorem lemma3_4 (S : Seed V r t) (ht : 2≤t) (tr : t<r) (hk : 2≤k)
    (strict : StrictFree S.E (r-t) t k) (girth : GirthAbove S (k/2)) :
    S.ratio/(t.factorial:ℝ)≤liminf (strictDensity r t k) atTop ∧
    liminf (strictDensity r t k) atTop≤liminf (density r t k) atTop :=
  packing_liminf tr.le (packing_lower S ht tr hk strict girth)

/-- The partial Steiner system from the single-edge seed: no t-set repeats
and every tight configuration of between two and k edges is excluded. -/
theorem high_girth_steiner (ht : 2≤t) (tr : t<r) (hk : 2≤k) (ε : ℝ) (pos : 0<ε) :
    ∀ᶠ n : ℕ in atTop,∃ H : Graph (Fin n),Uniform H r ∧
      (∀x : Finset (Fin n),x.card=t → (H.filter (fun e=>x⊆e)).card≤1) ∧
      (∀a,2≤a → a≤k → Free H ((r-t)*a+t) a) ∧ (1-ε)*(n.choose t:ℝ)≤H.card*(r.choose t:ℝ) :=
  steiner_of_supply r t k tr.le hk pos (pruned_supply (oneEdge r t) ht tr hk (oneEdge_strict r t k hk)
    (oneEdge_girth r t (k/2)) _ (lt_min (by positivity) (by norm_num)) (lt_of_le_of_lt (min_le_right ..) (by norm_num)))

theorem equation3 (ht : 2≤t) (tr : t<r) (hk : 2≤k) :
    1/((t.factorial:ℝ)*(r.choose t:ℝ))≤liminf (strictDensity r t k) atTop := by
  have lower := (lemma3_4 (oneEdge r t) ht tr hk (oneEdge_strict r t k hk) (oneEdge_girth r t (k/2))).1
  rw [oneEdge_ratio] at lower
  simpa only [div_div, mul_comm (r.choose t:ℝ) (t.factorial:ℝ)] using lower

end
end BrownErdosSos.Packing
