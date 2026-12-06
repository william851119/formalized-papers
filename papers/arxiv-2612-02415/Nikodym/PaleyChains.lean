import Nikodym.RankedBlocks

/-! A finite-field Paley chain gives one ranked block of two base-p digits.
The finite chains used below are from Krachun, arXiv:2608.01325, §2. -/

namespace Nikodym.SquareFreeConstruction

/-- A residue square step cannot move backwards in the order of this chain. -/
def IsPaleyChain {t p : ℕ} (s : Fin t → Fin p) : Prop :=
  ∀ a b : Fin t, ∀ z : Fin p, (s a).val + z.val^2 ≡ (s b).val [MOD p] → a.val ≤ b.val

def chainBlock {t p : ℕ} (prime : p.Prime) (s : Fin t → Fin p) (chain : IsPaleyChain s) :
    RankedBlock p t (Fin (t*p)) := by
  let v (u : Fin t × Fin p) := p*u.2.val+(s u.1).val
  have bound (u : Fin t × Fin p) : v u < p^2 := by
    calc
      _ < p*u.2.val+p := Nat.add_lt_add_left (s u.1).isLt _
      _ = p*(u.2.val+1) := by ring
      _ ≤ p^2 := by rw [sq]; exact Nat.mul_le_mul_left _ u.2.isLt
  let B : RankedBlock p t (Fin t × Fin p) := {
    pos := prime.pos
    val := fun u ↦ ⟨v u,bound u⟩
    height := fun u ↦ ⟨t-1-u.1.val,by have := u.1.isLt; omega⟩
    descending := by
      rintro ⟨a,i⟩ ⟨b,j⟩ z h
      change v (a,i) + z^2 ≡ v (b,j) [MOD p^2] at h
      have low := h.of_dvd (dvd_pow_self p (by decide : 2 ≠ 0))
      change p*i.val+(s a).val+z^2 ≡ p*j.val+(s b).val [MOD p] at low
      rw [Nat.add_assoc,Nat.modulus_mul_add_modEq_iff,Nat.modEq_modulus_mul_add_iff] at low
      let z₀ : Fin p := ⟨z%p,Nat.mod_lt _ prime.pos⟩
      have oriented := chain a b z₀ ((((Nat.mod_modEq z p).pow 2).add_left (s a).val).trans low)
      rcases lt_or_eq_of_le oriented with strict|eq
      · right
        change t-1-b.val < t-1-a.val
        have := b.isLt
        omega
      · have ab : a=b := Fin.ext eq
        subst b
        have single : p ∣ z^2 := Nat.left_modEq_add_iff.mp low.symm
        have both : p^2 ∣ z^2 := pow_dvd_pow_of_dvd (prime.dvd_of_dvd_pow single) 2
        have same := ((both.modEq_zero_nat.add_left (v (a,i))).symm.trans h)
        rw [Nat.add_zero] at same
        have values := same.eq_of_lt_of_lt (bound _) (bound _)
        change p*i.val+(s a).val = p*j.val+(s a).val at values
        exact Or.inl (Prod.ext rfl (Fin.ext (Nat.eq_of_mul_eq_mul_left prime.pos (Nat.add_right_cancel values)))) }
  exact B.reindex finProdFinEquiv.symm

end Nikodym.SquareFreeConstruction
