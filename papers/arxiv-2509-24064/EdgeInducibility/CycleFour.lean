import EdgeInducibility.TemplateCopies
import EdgeInducibility.IteratedBound
import EdgeInducibility.LocalPathCopies

namespace EdgeInducibility.LocalGraph
open Finset
open scoped Classical
noncomputable section

/-- The consistently locally directed four-cycle in the Section 6.1 construction. -/
def cycleFour : LocalGraph (Fin 4) where
  mult x y := if (x.2=true ∧ y.2=false ∧ y.1=x.1+1) ∨ (y.2=true ∧ x.2=false ∧ x.1=y.1+1) then 1 else 0
  symm x y := by split_ifs <;> tauto
  loopless v i j := by fin_cases v <;> cases i <;> cases j <;> decide

private theorem quadruple_wedge (c : Fin 4) : cycleFour.Wedge c (c-1) (c+1) := by
  refine ⟨⟨true,?_⟩,⟨false,?_⟩,?_⟩
  all_goals intro i j; fin_cases c <;> cases i <;> cases j <;> decide

theorem cycleFour_copies : pathThree.copies cycleFour=4 := by
  let f (c : Fin 4) : Finset (Fin 4) := {c,c-1,c+1}
  have inj : Function.Injective f := by
    intro i j eq
    apply ((quadruple_wedge i).triple_injective (quadruple_wedge j) ?_).1
    convert eq using 1 <;> ext x <;> simp [f]
  have sub : univ.image f ⊆ pathThree.copySets cycleFour := by
    rintro _ hx
    obtain ⟨c,_,rfl⟩ := mem_image.mp hx
    convert (quadruple_wedge c).copy using 1
    ext x
    simp [f]
  have lower := card_le_card sub
  rw [card_image_of_injective _ inj,card_univ,Fintype.card_fin] at lower
  exact Nat.le_antisymm (by simpa using copies_le_choose pathThree cycleFour) lower

/-- Iterating the four-cycle gives the unrestricted local path density at least two fifths. -/
theorem cycleFour_path_lower : 2/5 ≤ pathThree.inducibility false := by
  have recur (n : ℕ) : 4*n^Fintype.card (Fin 3)+4*pathThree.extremum n false≤pathThree.extremum (4*n) false := by
    obtain ⟨H,_,eq⟩ := pathThree.extremum_attained n false
    let σ (_ : Fin 4×Fin n) := Equiv.refl Bool
    have h := (template_copies pathThree cycleFour H σ (by decide)).trans
      (pathThree.count_le_extremum_card false _ (by simp))
    simpa only [cycleFour_copies,Fintype.card_fin,Fintype.card_prod,eq] using h
  have h := pathThree.template_density false 4 4 (by decide) (by norm_num) recur
  norm_num [Fintype.card_fin,Nat.factorial] at h ⊢
  exact h

end
end EdgeInducibility.LocalGraph
