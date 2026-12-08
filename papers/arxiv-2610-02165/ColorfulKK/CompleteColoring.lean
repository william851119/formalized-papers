import ColorfulKK.EdgeCounts
import Mathlib.Data.ZMod.Basic

namespace ColorfulKK.Clique
open Finset
open scoped Classical
noncomputable section

/-- Round-robin coloring with r odd colors. The extra vertex is the point
at infinity. Its edge to a has the only color missing at a, namely a+a. -/
private def roundColor {r : ℕ} : Option (ZMod r) → Option (ZMod r) → ZMod r
  | none,none => 0
  | none,some a | some a,none => a+a
  | some a,some b => a+b

private theorem roundColor_comm {r : ℕ} (a b : Option (ZMod r)) :
    roundColor a b = roundColor b a := by
  cases a <;> cases b <;> simp [roundColor,add_comm]

private theorem double_injective {r : ℕ} (h : Odd r) {a b : ZMod r} :
    a+a = b+b ↔ a=b := by
  refine ⟨fun e => sub_eq_zero.mp ((ZMod.add_self_eq_zero_iff_eq_zero h).mp ?_), by rintro rfl; rfl⟩
  linear_combination e

private theorem incident_unique {r : ℕ} (h : Odd r) {a b c : Option (ZMod r)}
    (ab : a ≠ b) (ac : a ≠ c) (eq : roundColor a b = roundColor a c) : b = c := by
  cases a <;> cases b <;> cases c <;> simp_all [roundColor,double_injective h]

def roundRobin (r : ℕ) [NeZero r] : Graph (Option (ZMod r)) r where
  color a b := if a=b then none else some (Fintype.equivFinOfCardEq (ZMod.card r) (roundColor a b))
  symm a b := by by_cases eq : a=b <;> simp [eq,eq_comm,roundColor_comm a b]
  loopless a := by simp

theorem roundRobin_proper {r : ℕ} [NeZero r] (h : Odd r) : (roundRobin r).Proper univ := by
  constructor
  · intro a _ b _ ab
    simp [roundRobin,ab]
  · intro a _ b _ c _ ab ac bc eq
    simp only [roundRobin,if_neg ab,if_neg ac,Option.some.injEq,Equiv.apply_eq_iff_eq] at eq
    exact bc (incident_unique h ab ac eq)

theorem roundRobin_count {r : ℕ} [NeZero r] (h : Odd r) (d : ℕ) :
    ((roundRobin r).cliques d).card = (r+1).choose d := by
  have eq : (roundRobin r).cliques d = (univ : Finset (Option (ZMod r))).powersetCard d := by
    ext S
    simp only [Graph.mem_cliques,mem_powersetCard,subset_univ,true_and]
    exact and_iff_left ((roundRobin r).proper_mono (subset_univ _) (roundRobin_proper h))
  rw [eq,card_powersetCard,card_univ,Fintype.card_option,ZMod.card]

end
end ColorfulKK.Clique
