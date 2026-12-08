import KKEntropy.HigherUpper
import Mathlib.Data.Fintype.Sum

namespace KKEntropy.Higher
open Finset
noncomputable section

abbrev TetVertex := Fin 4 ⊕ Fin 4
private abbrev u (i : Fin 4) : TetVertex := Sum.inl i
private abbrev v (i : Fin 4) : TetVertex := Sum.inr i
private def same (i j : Fin 4) := i.val % 2 = j.val % 2
private instance (i j : Fin 4) : Decidable (same i j) := inferInstanceAs (Decidable (_ % 2 = _ % 2))

private def triples (f : Fin 4 → Fin 4 → Finset TetVertex) (p : Fin 4 → Fin 4 → Prop)
    [∀ i j, Decidable (p i j)] :=
  ((univ : Finset (Fin 4 × Fin 4)).filter fun ij => p ij.1 ij.2).image fun ij => f ij.1 ij.2

private def red := triples (fun i j => {u i,u (i+1),v j}) same ∪
  triples (fun i j => {u i,v j,v (j+2)}) (fun _ j => j.val<2)

private def blue (literal : Bool) :=
  triples (fun i j => if literal then {u i,v i,v (i+1)} else {u i,v j,v (j+1)}) same ∪
  triples (fun i j => {u i,u (i+2),v j}) (fun i _ => i.val<2)

private def green := triples (fun i j => {u i,u (i+1),v j}) (fun i j => ¬same i j) ∪
  ((univ : Finset (Fin 4)).image v).powersetCard 3

private def yellow := triples (fun i j => {u i,v j,v (j+1)}) (fun i j => ¬same i j) ∪
  ((univ : Finset (Fin 4)).image u).powersetCard 3

/-- The first blue triple uses the parity-selected adjacent pair v_j,v_(j+1). -/
def tetraColor : Coloring TetVertex 4 := fun e =>
  if e∈red then some 0 else if e∈blue false then some 1 else
  if e∈green then some 2 else if e∈yellow then some 3 else none

theorem appendix_blue_subscript : (blue true).card=12 ∧ (blue false).card=16 := by decide +kernel

private def listedTetrahedra : Finset (Finset TetVertex) :=
  (univ : Finset TetVertex).powersetCard 4 |>.filter fun X =>
    (X∩((univ : Finset (Fin 4)).image u)).card=3 ∨ (X∩((univ : Finset (Fin 4)).image v)).card=3 ∨
      ∃ i j : Fin 4, X={u i,u (i+1),v j,v (j+1)}

set_option maxRecDepth 32000 in
/-- The edge classes, tetrahedron count, and the three types of tetrahedra in Appendix A. -/
theorem appendix_counts :
    (edges tetraColor 0).card=16 ∧ (edges tetraColor 1).card=16 ∧
    (edges tetraColor 2).card=12 ∧ (edges tetraColor 3).card=12 ∧
    (cliques tetraColor).card=48 ∧ cliques tetraColor=listedTetrahedra := by
  decide +kernel

/-- Appendix A provides an attainable ratio of three at d=4. -/
theorem appendixA : 3≤κ 4 := by
  obtain ⟨r,b,g,y,t,_⟩ := appendix_counts
  have ratio3 : ratio tetraColor=3 := by
    rw [ratio,Fin.prod_univ_four]
    norm_num [r,b,g,y,t]
  apply le_csSup (ratios_bddAbove (by decide : 2≤4))
  refine ⟨TetVertex,inferInstance,inferInstance,tetraColor,?_,ratio3.symm⟩
  intro i
  apply card_pos.mp
  fin_cases i <;> simp [r,b,g,y]

end
end KKEntropy.Higher
