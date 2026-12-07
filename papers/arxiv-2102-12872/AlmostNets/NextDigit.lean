import AlmostNets.RadixResidues

namespace AlmostNets
open Polynomial
open scoped Classical
noncomputable section
variable {q t : ℕ} [Fact q.Prime]

namespace Radix
variable (p : Radix q t)

def dropBlocks (p : Radix q t) : ℕ → Poly q → Poly q
  | 0,f => f
  | k+1,f => p.dropBlocks k (f/p.polynomial)

theorem blockPrefix_snoc (k : ℕ) (f : Poly q) :
    p.blockPrefix (k+1) f=p.blockPrefix k f*(q^t)+(p.digit (p.dropBlocks k f)).val := by
  induction k generalizing f with
  | zero => simp [blockPrefix,dropBlocks]
  | succ k ih =>
    rw [blockPrefix,ih,blockPrefix,dropBlocks,pow_succ]
    ring

private theorem div_shift (f u : Poly q) :
    (f+p.polynomial*u)/p.polynomial=f/p.polynomial+u := by
  have er : (f+p.polynomial*u)%p.polynomial=f%p.polynomial :=
    mod_eq_of_dvd_sub (by use u; ring)
  have hf := EuclideanDomain.div_add_mod f p.polynomial
  have hs := EuclideanDomain.div_add_mod (f+p.polynomial*u) p.polynomial
  apply mul_left_cancel₀ p.nonzero
  linear_combination hs-hf-er

theorem dropBlocks_shift (k : ℕ) (f u : Poly q) :
    p.dropBlocks k (f+p.polynomial^k*u)=p.dropBlocks k f+u := by
  induction k generalizing f with
  | zero => simp [dropBlocks]
  | succ k ih => rw [dropBlocks,dropBlocks,pow_succ',mul_assoc,p.div_shift,ih]

theorem digit_congr {f g : Poly q} (dv : p.polynomial ∣ f-g) : p.digit f=p.digit g :=
  congrArg (digitCode q t) (Subtype.ext (mod_eq_of_dvd_sub dv))

theorem digit_affine_remainders (a b g : Poly q) :
    p.digit (a+g*b)=p.digit ((p.remDigit a : Poly q)+g*(p.remDigit b : Poly q)) := by
  apply p.digit_congr
  use a/p.polynomial+g*(b/p.polynomial)
  change a+g*b-(a%p.polynomial+g*(b%p.polynomial))=_
  linear_combination -EuclideanDomain.div_add_mod a p.polynomial-g*EuclideanDomain.div_add_mod b p.polynomial

end Radix

/-- Split the last block of a fine address into a coarse prefix and a closed
integer interval of admissible digit codes. -/
theorem split_digit_band {J S v x a : ℕ} (hJ : 0<J) (hS : 0<S) (hx : x<J*S) :
    (v*(J*S)+x)/S=a ↔ v=a/J ∧ (a%J)*S ≤ x ∧ x<(a%J+1)*S := by
  have divx : x/S<J := (Nat.div_lt_iff_lt_mul hS).mpr hx
  have eq₁ : (v*(J*S)+x)/S=v*J+x/S := by
    rw [←Nat.mul_assoc,Nat.add_comm,Nat.add_mul_div_right _ _ hS,Nat.add_comm]
  have eq₂ : a=a/J*J+a%J := (Nat.div_add_mod' a J).symm
  rw [eq₁]
  have unique : v*J+x/S=a ↔ v=a/J ∧ x/S=a%J := by
    constructor
    · intro e
      have ed := congrArg (·/J) e
      have em := congrArg (·%J) e
      change (v*J+x/S)/J=a/J at ed
      change (v*J+x/S)%J=a%J at em
      rw [Nat.add_comm,Nat.add_mul_div_right _ _ hJ,Nat.div_eq_of_lt divx,Nat.zero_add] at ed
      rw [Nat.add_comm,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt divx] at em
      exact ⟨ed,em⟩
    · rintro ⟨rfl,ex⟩
      rw [ex]
      exact eq₂.symm
  rw [unique]
  apply and_congr_right
  intro _
  constructor
  · intro e
    exact ⟨(Nat.le_div_iff_mul_le hS).mp e.ge,(Nat.div_lt_iff_lt_mul hS).mp (by omega)⟩
  · rintro ⟨lo,hi⟩
    apply le_antisymm (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hS).mpr hi))
    exact (Nat.le_div_iff_mul_le hS).mpr lo

end
end AlmostNets
