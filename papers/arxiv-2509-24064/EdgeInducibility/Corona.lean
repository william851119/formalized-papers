import EdgeInducibility.Sandwich
import EdgeInducibility.Plain

namespace EdgeInducibility
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {V W : Type*} [Fintype V] [Fintype W]

/-- Section 3's auxiliary simple host records whether a cross edge joins
the two disjoint host edges that have been pinched. -/
theorem corona_pinch (G : SimpleGraph V) (H : SimpleGraph W) :
    copies (corona G) H ≤ copies G (Pinch.host H).forget :=
  (Pinch.copies_le (LocalGraph.plain G) (LocalGraph.plain_simple G) H).trans
    (card_le_card (LocalGraph.plain_copy_forgets G (Pinch.host H)))

def starWeight (s : ℕ) (x : W×Bool) : ℕ := if x.2 then 1 else s

/-- Attaching s leaves to each vertex of H gives at least s^v(G) extensions
of each ordinary induced copy of G, counted as distinct vertex subsets. -/
theorem star_copies (G : SimpleGraph V) (H : SimpleGraph W) (s : ℕ) :
    copies G H * s^Fintype.card V ≤ copies (corona G) (blowup (corona H) (starWeight s)) := by
  have base := Nat.mul_le_mul_right (s^Fintype.card V) (card_le_card (LocalGraph.plain_copy_lifts G H))
  have h := LocalGraph.weighted_pairSets (LocalGraph.plain G) (LocalGraph.plain H) (starWeight s) s
    (fun _=>by simp [starWeight])
  exact base.trans (h.trans (blowup_copies _ _ _))

/-- Theorem 3.2. The original vertices are the positive endpoints of the
distinguished matching; their negative endpoints are the new leaves. -/
theorem theorem3_2 (G : SimpleGraph V) :
    vertexInducibility G/((2:ℝ)^Fintype.card V*(Fintype.card V).factorial)=
    edgeInducibility (corona G)/(aut (corona G):ℝ) := by
  let L := LocalGraph.plain G
  have exact := L.theorem4_12 (LocalGraph.plain_simple G) (L.proposition4_9.mpr (LocalGraph.plain_acyclic G))
  simp only [L,LocalGraph.plain_inducibility] at exact
  have eq := le_antisymm exact.1 exact.2
  have fa : (0:ℝ)<(Fintype.card V).factorial := by positivity
  have au : (0:ℝ)<aut (corona G) := by exact_mod_cast aut_pos _
  rw [eq]
  change ((2:ℝ)^Fintype.card V*(Fintype.card V).factorial/(aut (corona G):ℝ)*edgeInducibility (corona G))/_=_
  field_simp

/-- Theorem 1.4, with its witness graph given explicitly by the corona. -/
theorem theorem1_4 (G : SimpleGraph V) :
    ∃ G' : SimpleGraph (V×Bool),vertexInducibility G/((2:ℝ)^Fintype.card V*(Fintype.card V).factorial)=
      edgeInducibility G'/(aut G':ℝ) := ⟨corona G,theorem3_2 G⟩

end
end EdgeInducibility
