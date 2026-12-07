import UniformWitnesses.Basic

namespace UniformWitnesses

open Finset
noncomputable section

/-- At n=d+2, omitting one of the (d+1)-subsets leaves precisely the full star
at its missing vertex. This boundary contradicts the printed range of Theorem 1.5. -/
theorem equality_at_d_add_two {d : ℕ} {F : Finset (Finset (Fin (d+2)))}
    (un : Uniform F (d+1)) (card : F.card=(d+1).choose d) : ∃ x, F=star x d := by
  let L := (univ : Finset (Fin (d+2))).powersetCard (d+1)
  have sub : F⊆L := fun X hX => mem_powersetCard_univ.mpr (un X hX)
  have ls : L.card=d+2 := by simp [L,card_powersetCard,Nat.choose_succ_self_right]
  have fc : F.card=d+1 := by simpa using card
  obtain ⟨D,hD⟩ := card_pos.mp (show 0<(L\F).card by rw [card_sdiff_of_subset sub,ls,fc]; omega)
  obtain ⟨hDL,hDF⟩ := mem_sdiff.mp hD
  have ds := mem_powersetCard_univ.mp hDL
  obtain ⟨x,hx⟩ := card_pos.mp (show 0<(univ\D).card by
    rw [card_sdiff_of_subset (subset_univ D),card_univ,Fintype.card_fin,ds]; omega)
  have hnot := (mem_sdiff.mp hx).2
  let T := (univ : Finset (Fin (d+2))).erase x
  have tc : T.card=d+1 := by simp [T,card_erase_of_mem]
  have eqD : D=T := eq_of_subset_of_card_le
    (fun v hv => mem_erase.mpr ⟨fun he => hnot (he ▸ hv),mem_univ _⟩) (by rw [tc,ds])
  refine ⟨x,eq_of_subset_of_card_le ?_ ?_⟩
  · intro X hX
    apply mem_filter.mpr
    refine ⟨SmallVC.Polynomial.mem_layer.mpr (un X hX),?_⟩
    by_contra hxx
    have eqX : X=T := eq_of_subset_of_card_le
      (fun v hv => mem_erase.mpr ⟨fun he => hxx (he ▸ hv),mem_univ _⟩) (by rw [tc,un X hX])
    exact hDF ((eqX.trans eqD.symm) ▸ hX)
  · rw [SmallVC.Polynomial.fullStar_card, Fintype.card_fin, fc]
    simp

/-- Every nonempty ground set below the corrected threshold forces a full star at equality. -/
theorem equality_below_threshold {d n : ℕ} {F : Finset (Finset (Fin n))}
    (hn : 0<n) (small : n≤d+2) (un : Uniform F (d+1))
    (size : F.card=(n-1).choose d) : ∃ x, F=star x d := by
  rcases eq_or_lt_of_le small with rfl|hlt
  · exact equality_at_d_add_two un (by simpa using size)
  · let x : Fin n := ⟨0,hn⟩
    refine ⟨x,eq_of_subset_of_card_le ?_ ?_⟩
    · intro X hX
      have entire : X=univ := eq_of_subset_of_card_le (subset_univ _)
        (by rw [card_univ,Fintype.card_fin,un X hX]; omega)
      exact mem_filter.mpr ⟨SmallVC.Polynomial.mem_layer.mpr (un X hX),entire ▸ mem_univ x⟩
    · rw [SmallVC.Polynomial.fullStar_card,Fintype.card_fin,size]

theorem theorem1_5_boundary :
    ¬∃ F : Finset (Finset (Fin 6)), Uniform F 5 ∧ UniformWitness F 3 ∧
      F.card=Nat.choose 5 4 ∧ ∀ x, F≠star x 4 := by
  rintro ⟨F,un,_,hc,nonstar⟩
  obtain ⟨x,he⟩ := equality_at_d_add_two (d:=4) un hc
  exact nonstar x he

end
end UniformWitnesses
