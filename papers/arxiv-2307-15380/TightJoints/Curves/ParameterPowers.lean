import TightJoints.Curves.LocalLength

namespace TightJoints.Curves

open Ideal
variable {R : Type*} [CommRing R] (m : Ideal R) {u : R}

/-- A generator of the cotangent line generates every higher graded piece. -/
theorem parameter_generates_powers (um : u ∈ m)
    (generates : m ≤ Ideal.span {u} ⊔ m ^ 2) (k : ℕ) :
    m ^ k ≤ Ideal.span {u ^ k} ⊔ m ^ (k+1) := by
  let I := Ideal.span {u}
  have le : I ≤ m := (m.span_singleton_le_iff_mem).mpr um
  have power (n : ℕ) : I ^ n ≤ m ^ n := pow_le_pow_left' le n
  have eq (n : ℕ) : I ^ n = Ideal.span {u ^ n} := Ideal.span_singleton_pow _ _
  rw [← eq]
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      m ^ (k+1) = m ^ k * m := pow_succ ..
      _ ≤ (I ^ k ⊔ m ^ (k+1)) * m := mul_le_mul_left ih _
      _ = I ^ k * m ⊔ m ^ (k+1+1) := by rw [Ideal.sup_mul, ← pow_succ]
      _ ≤ I ^ k * (I ⊔ m ^ 2) ⊔ m ^ (k+1+1) := sup_le_sup_right (mul_le_mul_right generates _) _
      _ ≤ I ^ (k+1) ⊔ m ^ (k+1+1) := by
        rw [Ideal.mul_sup, ← pow_succ]
        apply sup_le _ le_sup_right
        apply sup_le le_sup_left
        apply le_trans _ le_sup_right
        exact (mul_le_mul_left (power k) (m ^ 2)).trans_eq (pow_add m k 2).symm

theorem parameter_power_survives [IsDomain R] [IsNoetherianRing R] (proper : m ≠ ⊤)
    (nonzero : m ≠ ⊥) (um : u ∈ m) (generates : m ≤ Ideal.span {u} ⊔ m^2) (k : ℕ) :
    u ^ k ∉ m ^ (k+1) := by
  intro mem
  have le := parameter_generates_powers m um generates k
  exact (power_strict m proper nonzero k).not_ge (le.trans
    (sup_le ((m^(k+1)).span_singleton_le_iff_mem.mpr mem) le_rfl))

end TightJoints.Curves
