import BrownErdosSos.Seeds
import Mathlib.Tactic.Lift

namespace BrownErdosSos
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] {r t : ℕ}

/-- The unreserved sets whose minimum covering size must increase at the
next step of the seed construction. -/
def dangerous (S : Seed V r t) (b : ℕ) : Graph V :=
  ((univ : Finset V).powersetCard t).filter fun p=>p∉S.J ∧ mu S.E (r-t) t p≤↑(b+2)

theorem mem_dangerous (S : Seed V r t) (b : ℕ) (p : Finset V) :
    p∈dangerous S b ↔ p.card=t ∧ p∉S.J ∧ mu S.E (r-t) t p≤↑(b+2) := by
  simp [dangerous,mem_powersetCard]

/-- Fact 3.9. The upper of the two possible sizes would be odd and
would violate the second friendliness condition. -/
theorem fact3_9 (S : Seed V r t) {a b : ℕ} (friendly : Friendly S a b)
    (odd : Odd b) (width : b+2≤a) (p : Finset V) (hp : p∈dangerous S b) :
    mu S.E (r-t) t p=↑(b+1) := by
  obtain ⟨size,outside,small⟩ := (mem_dangerous S b p).mp hp
  have lower := friendly.girth p size outside
  have witness : ∃ B⊆S.E,Tight B (r-t) t ∧ p⊆vertices B ∧ B.card≤b+2 := by
    by_contra! none
    exact small.not_gt ((lt_mu_iff ..).mpr none)
  obtain ⟨B,sub,bt,covers,hi⟩ := witness
  have lo := (lt_mu_iff ..).mp lower B sub bt covers
  have no : B.card≠b+2 := by
    intro h
    have odd' : Odd (b+2) := by obtain ⟨j,hj⟩ := odd; exact ⟨j+1,by omega⟩
    have low : 3≤b+2 := by obtain ⟨j,hj⟩ := odd; omega
    have bad := friendly.oddFree _ low width odd' B sub h
    rw [←h] at bad
    exact bad.not_ge bt.2
  have eq : B.card=b+1 := by omega
  apply le_antisymm
  · by_contra! high
    exact ((lt_mu_iff ..).mp high B sub bt covers).ne' eq
  · lift mu S.E (r-t) t p to ℕ using (ne_top_of_le_ne_top (by simp) small) with m hm
    exact WithTop.coe_le_coe.mpr (Nat.succ_le_of_lt (WithTop.coe_lt_coe.mp lower))

theorem friendly_of_no_danger (S : Seed V r t) {a b : ℕ} (h : Friendly S a b)
    (clear : dangerous S b=∅) : Friendly S a (b+2) := by
  refine ⟨h.sparse,h.oddFree,?_⟩
  intro p size outside
  by_contra! small
  have member := (mem_dangerous S b p).mpr ⟨size,outside,small⟩
  simp [clear] at member

end
end BrownErdosSos
