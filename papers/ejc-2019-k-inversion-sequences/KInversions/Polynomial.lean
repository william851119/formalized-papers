import KInversions.Arrays
import KInversions.BlockEncoding
import KInversions.Lex
import KInversions.Foata
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.BigOperators

namespace KInversions

/-- In the proof of (2) the free choices of color are precisely the nonrecord positions. -/
noncomputable def blockFreeColors (n k : ℕ) (hk : 0 < k) :
    BlockPerm n k ≃ Σ π : Equiv.Perm (Fin n), (↥((leftMinSet π)ᶜ) → Fin k) := by
  classical
  refine
    { toFun := fun b => ⟨b.perm, fun i => b.color (b.perm i)⟩
      invFun := fun ⟨π, f⟩ =>
        { perm := π
          color := fun v =>
            if h : π.symm v ∈ (leftMinSet π)ᶜ then f ⟨π.symm v, h⟩ else ⟨0, hk⟩
          color_min := ?_ }
      left_inv := ?_
      right_inv := ?_ }
  · intro i hi
    simp [mem_leftMinSet.mpr hi]
  · intro b
    apply BlockPerm.ext
    · rfl
    funext v
    dsimp
    split_ifs with h
    · simp
    · apply Fin.ext
      have hi : LeftMin b.perm (b.perm.symm v) := mem_leftMinSet.mp (by simpa using h)
      simpa using (b.color_min _ hi).symm
  · rintro ⟨π, f⟩
    apply Sigma.ext
    · rfl
    apply heq_of_eq
    funext i
    simp [i.property]

/-- Equation (2), obtained by composing the three source bijections and summing the
colors of the nonrecord values. The identity also holds when evaluated in a semiring. -/
theorem equation2 {n k : ℕ} (hk : 0 < k) {R : Type*} [CommSemiring R] (x : R) :
    (∑ e : InvSeq n k, x ^ (invAscSet e).card) =
      ∑ π : Equiv.Perm (Fin n), x ^ (permAscSet π).card * (k : R) ^ (n - (leftMinSet π).card) := by
  classical
  rw [lemma5_sum hk, lemma8_sum]
  calc
    _ = ∑ b : BlockPerm n k, x ^ (permAscSet b.perm).card :=
      Fintype.sum_equiv (betaEquiv n k) _ _ fun b =>
        congrArg (fun s : Finset (Fin n) => x ^ s.card) (lemma2_1 b).2.1
    _ = ∑ s : (Σ π : Equiv.Perm (Fin n), (↥((leftMinSet π)ᶜ) → Fin k)),
          x ^ (permAscSet s.1).card :=
      Fintype.sum_equiv (blockFreeColors n k hk) _ _ fun _ => rfl
    _ = _ := by
      rw [Fintype.sum_sigma]
      apply Finset.sum_congr rfl
      intro π _
      simp [nsmul_eq_mul, mul_comm]

/-- Equation (1), using the fundamental transformation on the permutation side. -/
theorem equation1 {n k : ℕ} (hk : 0 < k) {R : Type*} [CommSemiring R] (x : R) :
    (∑ e : InvSeq n k, x ^ (invAscSet e).card) =
      ∑ π : Equiv.Perm (Fin n), x ^ (excedanceSet π).card * (k : R) ^ (n - cycleCount π) :=
  (equation2 hk x).trans (foata_weighted_sum n k x).symm

end KInversions
