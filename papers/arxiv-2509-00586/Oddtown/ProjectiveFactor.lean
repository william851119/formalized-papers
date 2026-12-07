import Oddtown.InnerRank
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.FieldTheory.Finite.Basic

namespace Oddtown.Projective
open Matrix Finset
open scoped Classical
noncomputable section

/-- Expand the determinant one row at a time. An ordered list of d
coordinates indexes each homogeneous monomial coming from its d rows. -/
theorem det_rows {R I : Type*} [CommRing R] [Fintype I] {d : ℕ}
    (a : I → R) (b : Fin d → I → Fin d → R) :
    Matrix.det (fun i => ∑ h, a h • b i h) =
      ∑ t : Fin d → I, (∏ i, a (t i)) * Matrix.det (fun i => b i (t i)) := by
  let D := (Matrix.detRowAlternating : (Fin d→R) [⋀^Fin d]→ₗ[R] R).toMultilinearMap
  change D (fun i => ∑ h, a h • b i h) = _
  rw [D.map_sum (fun i h => a h • b i h)]
  apply sum_congr rfl
  intro t _
  exact D.map_smul_univ (fun i => a (t i)) (fun i => b i (t i))

/-- Taking the m-th power of the resulting determinant uses ordered
products of m monomials, which factor separately in the two point indices. -/
theorem factored_det_power {R I X Y : Type*} [CommRing R] [Fintype I]
    {d : ℕ} (m : ℕ) (a : X → I → R) (b : Y → Fin d → I → Fin d → R) :
    FactorsThrough (R:=R) (fun x y => (Matrix.det (fun i => ∑ h, a x h • b y i h))^m)
      (Fintype.card I ^ (d*m)) := by
  let A : Matrix X (Fin m → Fin d → I) R := fun x t => ∏ j, ∏ i, a x (t j i)
  let B : Matrix (Fin m → Fin d → I) Y R := fun t y => ∏ j, Matrix.det (fun i => b y i (t j i))
  have eq : (fun x y => (Matrix.det (fun i => ∑ h, a x h • b y i h))^m) = A*B := by
    ext x y
    rw [det_rows]
    change _ = ∑ t : Fin m → Fin d → I, (∏ j, ∏ i, a x (t j i)) * ∏ j, Matrix.det (fun i => b y i (t j i))
    simpa only [prod_const,card_univ,Fintype.card_fin,prod_mul_distrib] using
      (Fintype.prod_sum (fun (_j : Fin m) (u : Fin d→I) =>
        (∏ i, a x (u i)) * Matrix.det (fun i => b y i (u i))))
  rw [eq]
  simpa [Fintype.card_fun,←pow_mul] using factorsThrough_mul A B

/-- Euler's exponent detects the nonzero residue modulo p, with values
zero and one already in the larger prime-power ring. -/
theorem power_indicator {p a : ℕ} (hp : p.Prime) (ha : 0<a) (z : ZMod (p^a))
    (red : ZMod (p^a) →+* ZMod p) :
    z^(p^a).totient = if red z=0 then 0 else 1 := by
  letI : NeZero (p^a) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have image : red z=(z.val : ZMod p) := by
    calc red z = red (z.val : ZMod (p^a)) := by rw [ZMod.natCast_zmod_val]
         _ = (z.val : ZMod p) := map_natCast _ _
  rw [image]
  by_cases div : p ∣ z.val
  · rw [if_pos ((ZMod.natCast_eq_zero_iff ..).mpr div),←ZMod.natCast_zmod_val z,←Nat.cast_pow]
    apply (ZMod.natCast_eq_zero_iff ..).mpr
    have lower : a ≤ (p^a).totient := by
      obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
      rw [Nat.totient_prime_pow_succ hp]
      exact (b.lt_pow_self hp.one_lt).trans_le (Nat.le_mul_of_pos_right _ (by have := hp.two_le; omega))
    exact (pow_dvd_pow p lower).trans (pow_dvd_pow_of_dvd div _)
  · rw [if_neg (fun eq => div ((ZMod.natCast_eq_zero_iff ..).mp eq))]
    have cop : z.val.Coprime (p^a) := (hp.coprime_iff_not_dvd.mpr div).symm.pow_right _
    have eq := (ZMod.natCast_eq_natCast_iff ..).mpr (Nat.ModEq.pow_totient cop)
    simpa using eq

end
end Oddtown.Projective
