import Oddtown.InnerRank
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Fin

namespace Oddtown
open Matrix Finset
open scoped Classical
noncomputable section

/-- Binary entries over any ambient coefficient ring. -/
def Binary {ι κ R : Type*} [Zero R] [One R] (A : Matrix ι κ R) : Prop :=
  ∀ i j, A i j=0 ∨ A i j=1

private def bit {ℓ : ℕ} (z : ZMod ℓ) (i : Fin (ℓ-1)) : ZMod ℓ := if i.val<z.val then 1 else 0

private theorem sum_bit {ℓ : ℕ} [NeZero ℓ] (z : ZMod ℓ) :
    ∑ i : Fin (ℓ-1), bit z i = z := by
  have le : z.val≤ℓ-1 := by have := ZMod.val_lt z; omega
  have total : (range (ℓ-1)).filter (·<z.val)=range z.val := by
    ext i
    simp only [mem_filter,mem_range]
    omega
  change (∑ i : Fin (ℓ-1), (fun j : ℕ => if j<z.val then (1:ZMod ℓ) else 0) i.val)=z
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => if j<z.val then (1:ZMod ℓ) else 0) (ℓ-1)]
  simp only [←Finset.sum_filter,total,sum_const,card_range,nsmul_eq_mul,mul_one,ZMod.natCast_zmod_val]

private abbrev Copies (ℓ : ℕ) := Unit ⊕ (Fin (ℓ-1) ⊕ Fin (ℓ-1))
private def leftCopy {ℓ : ℕ} (z : ZMod ℓ) : Copies ℓ→ZMod ℓ
  | .inl _ | .inr (.inl _) => z
  | .inr (.inr _) => 0
private def rightCopy {ℓ : ℕ} (z : ZMod ℓ) : Copies ℓ→ZMod ℓ
  | .inl _ | .inr (.inr _) => z
  | .inr (.inl _) => 0

private theorem repeat_zero {ℓ : ℕ} [NeZero ℓ] (v : ZMod ℓ) :
    v + ((ℓ-1:ℕ):ZMod ℓ)*v=0 := by
  rw [←one_add_mul,←Nat.cast_one,←Nat.cast_add,show 1+(ℓ-1)=ℓ by have := NeZero.ne ℓ; omega,
    ZMod.natCast_self,zero_mul]

private theorem copies_left {ℓ : ℕ} [NeZero ℓ] (x y : ZMod ℓ) :
    ∑ t : Copies ℓ, leftCopy x t*leftCopy y t=0 := by
  simpa [Fintype.sum_sum_type,leftCopy,nsmul_eq_mul] using repeat_zero (x*y)

private theorem copies_right {ℓ : ℕ} [NeZero ℓ] (x y : ZMod ℓ) :
    ∑ t : Copies ℓ, rightCopy x t*rightCopy y t=0 := by
  simpa [Fintype.sum_sum_type,rightCopy,nsmul_eq_mul] using repeat_zero (x*y)

private theorem copies_cross {ℓ : ℕ} (x y : ZMod ℓ) :
    ∑ t : Copies ℓ, leftCopy x t*rightCopy y t=x*y := by
  simp [Fintype.sum_sum_type,leftCopy,rightCopy]

/-- Lemma 2.8. Extra binary columns cancel a prescribed mixed Gram block,
and contribute zero to both diagonal Gram blocks. -/
theorem lemma2_8 {ℓ : ℕ} [NeZero ℓ] {ι κ : Type*} [Fintype κ] (W : Matrix ι κ (ZMod ℓ)) :
    ∃ s : ℕ, s ≤ (2*ℓ-1)*(ℓ-1)^2*innerRank W ∧
      ∃ U : Matrix ι (Fin s) (ZMod ℓ), ∃ V : Matrix κ (Fin s) (ZMod ℓ),
        Binary U ∧ Binary V ∧ U*U.transpose=0 ∧ V*V.transpose=0 ∧ U*V.transpose=-W := by
  let r := innerRank W
  obtain ⟨X,Y,fac⟩ := factorsThrough_innerRank W
  let J := Fin r × Fin (ℓ-1) × Fin (ℓ-1) × Copies ℓ
  let U : Matrix ι J (ZMod ℓ) := fun i a => leftCopy (bit (-X i a.1) a.2.1) a.2.2.2
  let V : Matrix κ J (ZMod ℓ) := fun j a => rightCopy (bit (Y a.1 j) a.2.2.1) a.2.2.2
  have bU : Binary U := by
    rintro i ⟨a,k,h,(_|(_|_))⟩ <;> by_cases t : k.val<(-X i a).val <;> simp [U,leftCopy,bit,t]
  have bV : Binary V := by
    rintro j ⟨a,k,h,(_|(_|_))⟩ <;> by_cases t : h.val<(Y a j).val <;> simp [V,rightCopy,bit,t]
  have uu : U*U.transpose=0 := by
    ext i j
    simp only [Matrix.mul_apply,J,Fintype.sum_prod_type,U,Matrix.transpose_apply,copies_left,
      Finset.sum_const_zero,Matrix.zero_apply]
  have vv : V*V.transpose=0 := by
    ext i j
    simp only [Matrix.mul_apply,J,Fintype.sum_prod_type,V,Matrix.transpose_apply,copies_right,
      Finset.sum_const_zero,Matrix.zero_apply]
  have uv : U*V.transpose=-W := by
    ext i j
    simp only [Matrix.mul_apply,J,Fintype.sum_prod_type,U,V,Matrix.transpose_apply,copies_cross,
      ←Finset.mul_sum,←Finset.sum_mul,sum_bit,neg_mul,Finset.sum_neg_distrib,Matrix.neg_apply]
    exact congrArg Neg.neg (congrArg (fun M => M i j) fac.symm)
  let e := (Fintype.equivFin J).symm
  have card : Fintype.card (Copies ℓ)=2*ℓ-1 := by
    simp only [Copies,Fintype.card_sum,Fintype.card_unit,Fintype.card_fin]
    have := NeZero.ne ℓ
    omega
  refine ⟨Fintype.card J,?_,U.submatrix id e,V.submatrix id e,
    (fun i j => bU i (e j)),(fun i j => bV i (e j)),?_,?_,?_⟩
  · simp only [J,Fintype.card_prod,Fintype.card_fin,card,r]
    exact le_of_eq (by ring)
  · rw [Matrix.transpose_submatrix,Matrix.submatrix_mul_equiv,uu]; rfl
  · rw [Matrix.transpose_submatrix,Matrix.submatrix_mul_equiv,vv]; rfl
  · rw [Matrix.transpose_submatrix,Matrix.submatrix_mul_equiv,uv]; rfl

end
end Oddtown
