import UniformWitnesses.Extremal
namespace UniformWitnesses.System
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {d s : ℕ} (M : System V d s)

/-- Equation (3). Each member counted for B contains B and the two distinct centers. -/
theorem equation3 (x : V) (sd : s+1≤d) :
    (((M.otherCenters x).biUnion M.members) ∩ star x d).card ≤
      (M.otherCenters x).card*(Fintype.card V-s-2).choose (d-s-1) := by
  let fibers (B : Finset V) := M.members B ∩ star x d
  have sub : ((M.otherCenters x).biUnion M.members) ∩ star x d ⊆ (M.otherCenters x).biUnion fibers := by
    intro X hX
    obtain ⟨h,st⟩ := mem_inter.mp hX
    obtain ⟨B,hB,hX⟩ := mem_biUnion.mp h
    exact mem_biUnion.mpr ⟨B,hB,mem_inter.mpr ⟨hX,st⟩⟩
  refine (card_le_card sub).trans (card_biUnion_le.trans ?_)
  calc
    _ ≤ ∑ _∈M.otherCenters x,(Fintype.card V-s-2).choose (d-s-1) := by
      apply sum_le_sum
      intro B h
      obtain ⟨hb,ne,fresh⟩ := mem_filter.mp h
      let S := insert x (insert (M.center B) B)
      have sz : S.card=s+2 := by
        dsimp only [S]
        rw [card_insert_of_notMem (by simp [fresh,ne.symm]),
          card_insert_of_notMem (M.center_notMem hb),M.b1_card hb]
      have sup : fibers B ⊆ ((univ : Finset V).powersetCard (d+1)).filter (S⊆·) := by
        intro X hX
        obtain ⟨f,st⟩ := mem_inter.mp hX
        obtain ⟨hx,bs⟩ := M.member_data f
        exact mem_filter.mpr ⟨mem_powersetCard_univ.mpr (M.uniform X hx),
          insert_subset (mem_filter.mp st).2 (insert_subset (M.center_mem hb hx bs) bs)⟩
      have c := card_le_card sup
      rw [card_filter_powersetCard_subset S univ _ (subset_univ _) (by omega),sz,card_univ] at c
      rwa [show Fintype.card V-(s+2)=Fintype.card V-s-2 by omega,
        show d+1-(s+2)=d-s-1 by omega] at c
    _ = _ := by simp

/-- Equation (2), strengthened by charging all retained star members separately.
The off-star large fibers supply the error term. -/
theorem equation2 (x : V) (sd : s+1≤d) (space : 2*(d+1)≤Fintype.card V)
    (room : 2*lossFactor (d+1-(s+1))*(d+1)≤Fintype.card V) :
    (M.F.card+(M.forbiddenAway x).card)*Fintype.card V ≤
      (Fintype.card V-1).choose d*Fintype.card V+
      thinFactor d s (s+1)*(star x d\M.F).card := by
  let big := ∑ B∈M.awayLarge x, ((M.members B).filter (x∉·)).card
  have outside := M.outside_cover x
  have disc := M.restricted_capacity x
  have f := card_sdiff_add_card_inter M.F (star x d)
  have st := card_sdiff_add_card_inter (star x d) M.F
  rw [inter_comm] at st
  have cap : M.F.card+(M.forbiddenAway x).card ≤ (star x d).card+big := by dsimp only [big]; omega
  have small := M.claim2_12_outside x sd space room
  rw [SmallVC.Polynomial.fullStar_card] at cap
  refine (Nat.mul_le_mul_right _ cap).trans ?_
  rw [Nat.add_mul]
  exact Nat.add_le_add_left small _

end
end UniformWitnesses.System
