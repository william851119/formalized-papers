import AlmostNets.PolynomialDigits
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.LinearCombination

namespace AlmostNets
open Polynomial
open scoped Classical
noncomputable section
variable {q t : ℕ} [Fact q.Prime]

private theorem blocks_eq {m a b x y : ℕ} (hx : x<m) (hy : y<m) :
    a*m+x=b*m+y ↔ a=b ∧ x=y := by
  constructor
  · intro h
    have ord : ∀ {a b x y : ℕ}, x<m → a*m+x=b*m+y → b≤a := by
      intro a b x y hxm he
      by_contra! hab
      have lt : a*m+x < (a+1)*m := by simpa [add_mul] using Nat.add_lt_add_left hxm (a*m)
      have le : (a+1)*m ≤ b*m := Nat.mul_le_mul_right _ hab
      omega
    obtain rfl := le_antisymm (ord hy h.symm) (ord hx h)
    exact ⟨rfl,Nat.add_left_cancel h⟩
  · rintro ⟨rfl,rfl⟩
    rfl

namespace Radix
variable (p : Radix q t)

private theorem sub_of_rem_eq {f g : Poly q} (hr : f%p.polynomial=g%p.polynomial) :
    f-g=p.polynomial*(f/p.polynomial-g/p.polynomial) := by
  have hf := EuclideanDomain.div_add_mod f p.polynomial
  have hg := EuclideanDomain.div_add_mod g p.polynomial
  linear_combination -hf+hg+hr

theorem blockPrefix_eq_iff (k : ℕ) (f g : Poly q) :
    p.blockPrefix k f=p.blockPrefix k g ↔ p.polynomial^k ∣ f-g := by
  induction k generalizing f g with
  | zero => simp [blockPrefix]
  | succ k ih =>
    rw [blockPrefix,blockPrefix,blocks_eq (p.prefix_lt k _) (p.prefix_lt k _)]
    constructor
    · rintro ⟨digits,rest⟩
      have mr := congrArg Subtype.val ((digitCode q t).injective (Fin.ext digits))
      have er : f%p.polynomial=g%p.polynomial := mr
      rw [p.sub_of_rem_eq er,pow_succ']
      exact mul_dvd_mul_left _ ((ih ..).mp rest)
    · intro h
      have dv : p.polynomial ∣ f-g := (dvd_pow_self _ (Nat.succ_ne_zero k)).trans h
      have er := mod_eq_of_dvd_sub dv
      have ed : p.remDigit f=p.remDigit g := Subtype.ext er
      refine ⟨by simp only [digit,ed],(ih ..).mpr ?_⟩
      rw [p.sub_of_rem_eq er,pow_succ'] at h
      exact (mul_dvd_mul_iff_left p.nonzero).mp h

theorem coordinate_injective : Function.Injective p.coordinate := by
  intro f g ef
  let k := (f-g).natDegree+1
  have ep : p.blockPrefix k f=p.blockPrefix k g := by
    apply (p.coordinate_cell f).1
    rw [ef]
    exact (p.coordinate_cell g).2 rfl
  have h := (p.blockPrefix_eq_iff k f g).mp ep
  by_contra ne
  have le := natDegree_le_of_dvd h (sub_ne_zero.mpr ne)
  rw [natDegree_pow,p.degree_eq] at le
  have lo : k ≤ t*k := Nat.le_mul_of_pos_left k p.positive
  rw [Nat.mul_comm] at lo
  dsimp [k] at *
  omega

end Radix
end
end AlmostNets
