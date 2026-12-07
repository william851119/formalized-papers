import Oddtown.ProjectiveRank
import Oddtown.Basic

namespace Oddtown
open Finset Matrix
open scoped Classical
noncomputable section

variable {ℓ : ℕ}

/-- The prime-power modulus belonging to one distinct prime of ℓ. -/
def primePower (i : ℓ.primeFactors) := i.val^(ℓ.factorization i.val)

/-- Extension degree and logarithmic exponent in (3) and (5). -/
def extensionDegree (i t : ℓ.primeFactors) := orderOf (t.val : ZMod (primePower i))
def blockDegree (i t : ℓ.primeFactors) := extensionDegree i t * (primePower t).totient

namespace ProjectiveBlock

abbrev Other (i : ℓ.primeFactors) := {t : ℓ.primeFactors // t≠i}
def q (i t : ℓ.primeFactors) := t.val^(extensionDegree i t)

theorem prime_exp_pos (i : ℓ.primeFactors) : 0<ℓ.factorization i.val := by
  obtain ⟨prime,div,pos⟩ := Nat.mem_primeFactors.mp i.2
  exact prime.factorization_pos_of_dvd pos div

theorem modulus_gt_one (i : ℓ.primeFactors) : 1<primePower i :=
  Nat.one_lt_pow (prime_exp_pos i).ne' (Nat.prime_of_mem_primeFactors i.2).one_lt

theorem extension_pos {i t : ℓ.primeFactors} (diff : t≠i) : 0<extensionDegree i t := by
  have cop : t.val.Coprime i.val := (Nat.coprime_primes (Nat.prime_of_mem_primeFactors t.2)
    (Nat.prime_of_mem_primeFactors i.2)).mpr (fun eq => diff (Subtype.ext eq))
  have rel : t.val.Coprime (primePower i) := cop.pow_right _
  let u := ZMod.unitOfCoprime t.val rel
  letI : NeZero (primePower i) := ⟨(modulus_gt_one i).ne_zero⟩
  change 0<orderOf (t.val : ZMod (primePower i))
  rw [←ZMod.coe_unitOfCoprime t.val rel,orderOf_units]
  exact orderOf_pos u

theorem q_gt_one {i t : ℓ.primeFactors} (diff : t≠i) : 1<q i t :=
  Nat.one_lt_pow (extension_pos diff).ne' (Nat.prime_of_mem_primeFactors t.2).one_lt

theorem q_mod (i t : ℓ.primeFactors) : (q i t : ZMod (primePower i))=1 := by
  simp only [q,extensionDegree,Nat.cast_pow,pow_orderOf_eq_one]

instance prime_fact (i : ℓ.primeFactors) : Fact i.val.Prime := ⟨Nat.prime_of_mem_primeFactors i.2⟩

abbrev FieldAt (i t : ℓ.primeFactors) := GaloisField t.val (extensionDegree i t)

theorem field_size {i t : ℓ.primeFactors} (diff : t≠i) :
    Fintype.card (FieldAt i t) = q i t := by
  rw [Fintype.card_eq_nat_card]
  exact GaloisField.card _ _ (extension_pos diff).ne'

theorem factor_order {i t : ℓ.primeFactors} (diff : t≠i) (s : ℕ) :
    Fintype.card (Projective.Point (FieldAt i t) s) = ∑ j ∈ range s, q i t ^ j := by
  rw [Fintype.card_eq_nat_card]
  simpa [Nat.card_eq_fintype_card,field_size diff] using
    (Projectivization.card_of_finrank (FieldAt i t) (Fin s→FieldAt i t) (n:=s) (by simp))

theorem factor_order_le {i t : ℓ.primeFactors} (diff : t≠i) (s : ℕ) :
    Fintype.card (Projective.Point (FieldAt i t) s) ≤ q i t^s := by
  rw [Projective.card_points,field_size diff]
  exact (Nat.div_le_self ..).trans (Nat.sub_le ..)

theorem factor_order_ge {i t : ℓ.primeFactors} (diff : t≠i) {s : ℕ} (pos : 0<s) :
    q i t^(s-1) ≤ Fintype.card (Projective.Point (FieldAt i t) s) := by
  rw [factor_order diff]
  exact single_le_sum (fun x _ => Nat.zero_le (q i t^x)) (mem_range.mpr (by omega))

end ProjectiveBlock
end
end Oddtown
