import EdgeInducibility.SmallFamilies
import EdgeInducibility.Paw
import EdgeInducibility.CoronaExample
import EdgeInducibility.SixPath
import EdgeInducibility.MatchingDensity
import EdgeInducibility.CliqueDensity

namespace EdgeInducibility
open SimpleGraph LocalGraph
open scoped Classical
noncomputable section

private def pathWord (i : Fin 4) : Bool×Bool := (i.val≥2,decide (i.val=1 ∨ i.val=2))
private def pathIndex (p : Bool×Bool) : Fin 4 := if p.1 then (if p.2 then 2 else 3) else (if p.2 then 1 else 0)

/-- The increasing path order is leaf, central vertex, central vertex, leaf. -/
def pathFourIso : pathGraph 4 ≃g corona (⊤ : SimpleGraph Bool) where
  toFun := pathWord
  invFun := pathIndex
  left_inv := by decide
  right_inv := by decide
  map_rel_iff' := by
    intro x y
    change ((pathWord x).1=(pathWord y).1 ∧ (pathWord x).2≠(pathWord y).2 ∨ _) ↔ _
    rw [LocalGraph.plain_positive,pathGraph_adj]
    change _ ∨ _ ∧ _ ∧ (pathWord x).1≠(pathWord y).1 ↔ _
    exact (show ∀x y : Fin 4, ((pathWord x).1=(pathWord y).1 ∧ (pathWord x).2≠(pathWord y).2 ∨
      (pathWord x).2=true ∧ (pathWord y).2=true ∧ (pathWord x).1≠(pathWord y).1) ↔
      x.val+1=y.val ∨ y.val+1=x.val by decide) x y

/-- The Section 5 proof of the four-vertex path entry, specializing the two
local inducibilities in Theorem 4.12 to the single unsigned edge. -/
theorem path_four_density : edgeInducibility (pathGraph 4)=1/4 := by
  let G := (⊤ : SimpleGraph Bool)
  let L := LocalGraph.plain G
  have both := L.theorem4_12 (plain_simple G) (L.proposition4_9.mpr (plain_acyclic G))
  rw [plain_inducibility,plain_inducibility,complete_vertexInducibility] at both
  change 1≤(2:ℝ)^Fintype.card Bool*(Fintype.card Bool).factorial/(aut (corona G):ℝ)*edgeInducibility (corona G) ∧
    (2:ℝ)^Fintype.card Bool*(Fintype.card Bool).factorial/(aut (corona G):ℝ)*edgeInducibility (corona G)≤1 at both
  rw [corona_edge_aut] at both
  norm_num [Nat.factorial] at both
  rw [edgeInducibility_iso pathFourIso]
  change edgeInducibility (corona G)=1/4
  linarith [both.1,both.2]

/-- The three densities and bounds stated together in Theorem 1.6. -/
theorem theorem1_6 : edgeInducibility Paw.graph=1/4 ∧ edgeInducibility (pathGraph 4)=1/4 ∧
    5/372≤edgeInducibility (pathGraph 6) ∧ edgeInducibility (pathGraph 6)≤1/36 :=
  ⟨Paw.density,path_four_density,LocalGraph.theorem4_13⟩

/-- The ten isomorphism types in Table 1, in the order of the paper. -/
theorem theorem5_1 :
    edgeInducibility (TwoParts.star 2)=1/4 ∧ edgeInducibility (TwoParts.star 3)=1/8 ∧
    edgeInducibility (TwoParts.balanced false 2)=1/2 ∧ edgeInducibility (matchingHost 2)=1 ∧
    edgeInducibility (completeGraph (Fin 2))=1 ∧ edgeInducibility (completeGraph (Fin 3))=1 ∧
    edgeInducibility (completeGraph (Fin 4))=1 ∧ edgeInducibility (pathGraph 4)=1/4 ∧
    edgeInducibility Paw.graph=1/4 ∧ edgeInducibility (TwoParts.balanced true 2)=1/4 := by
  refine ⟨?_,?_,?_,matching_density 2,clique_density (by decide),clique_density (by decide),
    clique_density (by decide),path_four_density,Paw.density,?_⟩
  · norm_num [TwoParts.star_density (t:=2) (by decide)]
  · norm_num [TwoParts.star_density (t:=3) (by decide)]
  · norm_num [TwoParts.balanced_density false (t:=2) (by decide)]
  · norm_num [TwoParts.balanced_density true (t:=2) (by decide)]

end
end EdgeInducibility
