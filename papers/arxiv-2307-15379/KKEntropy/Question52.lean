import KKEntropy.MarkedShearer

namespace KKEntropy.Questions
open Finset Real
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

private theorem four_mark (E₂ E₃ : Finset (Finset V)) (D : fourSets E₂ E₃) :
    ∃ P∈E₂,P⊆D.val ∧ ∀ v∈P,D.val.erase v∈E₃ := by
  simpa only [goodFour,decide_eq_true_eq] using (mem_filter.mp D.property).2

def fourMarking (E₂ E₃ : Finset (Finset V)) (u₂ : ∀ P∈E₂,P.card=2) :
    Marking (fourSets E₂ E₃) 2 2 where
  mark D := (four_mark E₂ E₃ D).choose
  sub D := (four_mark E₂ E₃ D).choose_spec.2.1
  marked D := u₂ _ (four_mark E₂ E₃ D).choose_spec.1
  other D := by
    rw [card_sdiff_of_subset (four_mark E₂ E₃ D).choose_spec.2.1,
      u₂ _ (four_mark E₂ E₃ D).choose_spec.1,
      mem_powersetCard_univ.mp (mem_filter.mp D.property).1]

private def sections : Fin 3 → Finset (Fin 4) := ![univ.erase 2,univ.erase 3,{2,3}]

/-- The 9/2 bound in Question 5.2, using projections to 123, 124 and 34. -/
theorem question5_2_shearer : Question5_2Bound (9/2) := by
  intro n E₂ E₃ u₂ u₃
  by_cases ne : (fourSets E₂ E₃).Nonempty
  · let M := fourMarking E₂ E₃ u₂
    let H : Fin 3 → Finset (Finset (Fin n)) := ![E₃,E₃,E₂]
    have cover : ∀ i : Fin 4,2≤(univ.filter (fun j => i∈sections j)).card := by decide +kernel
    have sizes : ∀ j E, E∈H j → E.card=(sections j).card := by
      intro j E he
      fin_cases j
      · exact u₃ _ he
      · exact u₃ _ he
      · exact u₂ _ he
    have edge (j : Fin 3) (z : M.Label) : (sections j).image (M.word z)∈H j := by
      have erase (i : Fin 2) :
          (univ.erase (Fin.natAdd 2 i)).image (M.word z)∈E₃ := by
        rw [image_erase (M.injective_word z),M.word_set]
        apply (four_mark _ _ z.1).choose_spec.2.2
        change M.word z (Fin.natAdd 2 i) ∈ M.mark z.1
        rw [←M.right_set z]
        exact mem_image.mpr ⟨i,mem_univ _,rfl⟩
      fin_cases j
      · exact erase 0
      · exact erase 1
      · have eq : ({2,3} : Finset (Fin 4))=univ.image (Fin.natAdd 2 : Fin 2 → _) := by decide
        change ({2,3} : Finset (Fin 4)).image (M.word z) ∈ E₂
        rw [eq,image_image]
        change univ.image (fun i : Fin 2 => M.word z (Fin.natAdd 2 i))∈E₂
        rw [M.right_set]
        exact (four_mark _ _ z.1).choose_spec.1
    have h := marked_shearer M ne sections H 2 cover sizes edge
    simp [sections,H,Fin.prod_univ_succ,Nat.factorial,Finset.card_erase_of_mem] at h
    have hh : (((fourSets E₂ E₃).card:ℝ)*(2*2))^2 ≤
        ((E₃.card:ℝ)*6)*(((E₃.card:ℝ)*6)*((E₂.card:ℝ)*2)) := by exact_mod_cast h
    nlinarith only [hh]
  · rw [not_nonempty_iff_eq_empty.mp ne]
    simp only [card_empty,Nat.cast_zero,zero_pow,OfNat.ofNat_ne_zero,ne_eq,not_false_eq_true]
    positivity

end
end KKEntropy.Questions
