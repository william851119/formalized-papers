import UniformWitnesses.ApproxModal
import UniformWitnesses.Injection
import Mathlib.Data.Finset.SymmDiff

namespace UniformWitnesses.System
open Finset
open scoped Classical symmDiff
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {d s : ℕ} (M : System V d s)

theorem singleton_fiber_count {B : Finset V} (hb : B∈M.B1) (sd : s≤d) :
    (M.members B).card ≤ (Fintype.card V)^(d-s) := by
  let C := insert (M.center B) B
  have cs : C.card=s+1 := by rw [show C=insert (M.center B) B from rfl,
    card_insert_of_notMem (M.center_notMem hb), M.b1_card hb]
  have sub : M.members B ⊆ ((univ : Finset V).powersetCard (d+1)).filter (C⊆·) := by
    intro X hx
    obtain ⟨f,bs⟩ := M.member_data hx
    exact mem_filter.mpr ⟨mem_powersetCard_univ.mpr (M.uniform _ f),
      insert_subset (M.center_mem hb f bs) bs⟩
  have h := card_le_card sub
  rw [card_filter_powersetCard_subset C univ _ (subset_univ _) (by omega),card_univ,cs,
    show d+1-(s+1)=d-s by omega] at h
  exact h.trans ((Nat.choose_le_pow ..).trans (Nat.pow_le_pow_left (Nat.sub_le ..) _))

theorem singleton_union_count {W : Finset (Finset V)} (sub : W⊆M.B1) (sd : s≤d) :
    (W.biUnion M.members).card ≤ W.card*(Fintype.card V)^(d-s) := by
  refine card_biUnion_le.trans ?_
  calc
    _ ≤ ∑ _∈W, (Fintype.card V)^(d-s) :=
      sum_le_sum fun B hB => M.singleton_fiber_count (sub hB) sd
    _ = _ := by simp

theorem outside_count (x : V) (sd : s≤d) :
    (M.F\star x d).card≤M.Flarge.card+M.exceptions x*(Fintype.card V)^(d-s) := by
  let W := M.B1.filter fun B => M.center B≠x
  have sub : M.F\star x d⊆M.Flarge ∪ W.biUnion M.members := by
    intro X h
    obtain ⟨f,out⟩ := mem_sdiff.mp h
    have F := f
    rw [M.family_union] at f
    rcases mem_union.mp f with a|b
    · obtain ⟨B,b,hx⟩ := mem_biUnion.mp a
      have diff : M.center B≠x := by
        intro eq
        exact out (mem_filter.mpr ⟨SmallVC.Polynomial.mem_layer.mpr (M.uniform _ F),
          eq ▸ M.center_mem b F (M.member_data hx).2⟩)
      exact mem_union_right _ (mem_biUnion.mpr ⟨B,mem_filter.mpr ⟨b,diff⟩,hx⟩)
    · exact mem_union_left _ b
  have b := M.singleton_union_count (show W⊆M.B1 from filter_subset ..) sd
  simpa only [W,M.exceptions_card] using
    (card_le_card sub).trans ((card_union_le ..).trans (Nat.add_le_add_left b _))

theorem symmDiff_count (x : V) :
    (M.F ∆ star x d).card + M.F.card ≤ (Fintype.card V-1).choose d+2*(M.F\star x d).card := by
  rw [Finset.symmDiff_def,← SmallVC.Polynomial.fullStar_card x d]
  have u := card_union_le (M.F\star x d) (star x d\M.F)
  have a := card_sdiff_add_card_inter M.F (star x d)
  have b := card_sdiff_add_card_inter (star x d) M.F
  rw [inter_comm] at b
  change _ ≤ (star x d).card+_
  omega

end
end UniformWitnesses.System
