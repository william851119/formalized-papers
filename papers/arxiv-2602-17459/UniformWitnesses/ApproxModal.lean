import UniformWitnesses.ApproxPairs
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

namespace UniformWitnesses.System
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {d s : ℕ} (M : System V d s)

def centered (x : V) := M.B1.filter fun B => M.center B=x
def Modal (x : V) := ∀ y, (M.centered y).card≤(M.centered x).card
def exceptions (x : V) := M.B1.card-(M.centered x).card

theorem exists_modal [Fintype V] (pos : 0<Fintype.card V) : ∃ x, M.Modal x := by
  letI : Nonempty V := Fintype.card_pos_iff.mp pos
  obtain ⟨x,_,hx⟩ := exists_max_image (univ : Finset V) (fun y => (M.centered y).card) univ_nonempty
  exact ⟨x,fun y => hx y (mem_univ _)⟩

theorem exceptions_card (x : V) : (M.B1.filter (fun B => M.center B≠x)).card=M.exceptions x := by
  have eq : M.B1.filter (fun B => M.center B≠x)=M.B1\M.centered x := by
    ext B
    simp only [mem_filter, mem_sdiff, centered]
    tauto
  rw [eq, card_sdiff_of_subset (show M.centered x⊆M.B1 from filter_subset ..)]
  rfl

variable [Fintype V]
theorem through_vertex (hs : 1≤s) (x : V) :
    (M.B1.filter (x∈·)).card≤(Fintype.card V-1).choose (s-1) := by
  let S := (univ : Finset V).powersetCard s
  have sub : M.B1.filter (x∈·) ⊆ S.filter ({x}⊆·) := by
    intro B hb
    obtain ⟨b,hx⟩ := mem_filter.mp hb
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,M.b1_card b⟩,singleton_subset_iff.mpr hx⟩
  have h := card_filter_powersetCard_subset ({x} : Finset V) univ s (subset_univ _) (by simpa using hs)
  simpa only [S,h,card_univ,card_singleton] using card_le_card sub

theorem pair_lower {x : V} (hx : M.Modal x) (hs : 1≤s) :
    M.B1.card*M.exceptions x ≤ M.pairs.card+
      2*M.B1.card*(Fintype.card V-1).choose (s-1) := by
  let dist := (M.B1 ×ˢ M.B1).filter fun p => M.center p.2≠M.center p.1
  let cross := (M.B1 ×ˢ M.B1).filter fun p => M.center p.1∈p.2
  let back := (M.B1 ×ˢ M.B1).filter fun p => M.center p.2∈p.1
  have lo : M.B1.card*M.exceptions x ≤ dist.card := by
    dsimp only [dist]
    rw [card_filter,sum_product]
    calc
      _ = ∑ _∈M.B1, M.exceptions x := by simp
      _ ≤ _ := by
        apply sum_le_sum
        intro B _
        rw [← card_filter]
        change M.exceptions x ≤ (M.B1.filter fun D => M.center D≠M.center B).card
        rw [M.exceptions_card]
        exact Nat.sub_le_sub_left (hx (M.center B)) _
  have cb : cross.card ≤ M.B1.card*(Fintype.card V-1).choose (s-1) := by
    dsimp only [cross]
    rw [card_filter,sum_product]
    calc
      _ ≤ ∑ _∈M.B1, (Fintype.card V-1).choose (s-1) := by
        apply sum_le_sum
        intro B _
        rw [← card_filter]
        exact M.through_vertex hs (M.center B)
      _ = _ := by simp
  have bb : back.card=cross.card := by
    dsimp only [back,cross]
    rw [card_filter,card_filter,sum_product_right,sum_product]
  have sub : dist⊆(M.pairs∪cross)∪back := by
    intro p hp
    obtain ⟨hp,ne⟩ := mem_filter.mp hp
    by_cases a : M.center p.1∈p.2
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hp,a⟩))
    by_cases b : M.center p.2∈p.1
    · exact mem_union_right _ (mem_filter.mpr ⟨hp,b⟩)
    exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hp,Ne.symm ne,a,b⟩))
  have upper := (card_le_card sub).trans (card_union_le ..)
  have upper' := card_union_le M.pairs cross
  rw [show 2*M.B1.card*(Fintype.card V-1).choose (s-1)=
    2*(M.B1.card*(Fintype.card V-1).choose (s-1)) by ring]
  omega

/-- Claim 2.9 with a positive explicit constant and natural subtraction. -/
theorem claim2_9 {x : V} (hx : M.Modal x) (hs : 1≤s) (hd : 2*s≤d)
    (space : 2*(d+1)≤Fintype.card V) :
    M.B1.card*(M.exceptions x-2*(Fintype.card V-1).choose (s-1))*
      (Fintype.card V)^(d-2*s) ≤
      ((2^(d-2*s)*(d-2*s).factorial)*(d.choose s)^2)*M.U.card := by
  have h := M.pair_lower hx hs
  have t : M.B1.card*(M.exceptions x-2*(Fintype.card V-1).choose (s-1))≤M.pairs.card := by
    rw [Nat.mul_sub]
    rw [show M.B1.card*(2*(Fintype.card V-1).choose (s-1))=
      2*M.B1.card*(Fintype.card V-1).choose (s-1) by ring]
    omega
  exact (Nat.mul_le_mul_right _ t).trans (M.forbidden_incidence_power Subset.rfl hd space)

end
end UniformWitnesses.System
