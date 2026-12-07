import Oddtown.InnerRank
import Oddtown.UpperComponents
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Data.ZMod.Basic

namespace Oddtown
open Finset Matrix Module
open scoped Classical
noncomputable section

/-- Over a field, the column span supplies a factorization of minimal width. -/
theorem innerRank_eq_rank {K I J : Type*} [Field K] [Fintype I] [Fintype J]
    (A : Matrix I J K) : innerRank A=A.rank := by
  let V := Submodule.span K (Set.range A.col)
  let b := Module.finBasis K V
  let X : Matrix I (Fin (finrank K V)) K := fun i t => (b t).1 i
  let v (j:J) : V := ⟨A.col j,Submodule.subset_span (Set.mem_range_self _)⟩
  let Y : Matrix (Fin (finrank K V)) J K := fun t j => b.repr (v j) t
  have fac : A=X*Y := by
    ext i j
    have eq := congrArg (fun z : V => z.val i) (b.sum_repr (v j))
    simpa only [Submodule.coe_sum,Finset.sum_apply,SetLike.val_smul,Pi.smul_apply,
      smul_eq_mul,v,Matrix.col_apply,Matrix.mul_apply,X,Y,mul_comm] using eq.symm
  apply Nat.le_antisymm
  · rw [rank_eq_finrank_span_cols]
    exact factorsThrough_iff.mp ⟨X,Y,fac⟩
  · obtain ⟨U,W,eq⟩ := factorsThrough_innerRank A
    exact (congrArg Matrix.rank eq).le.trans ((rank_mul_le_left U W).trans
      (U.rank_le_card_width.trans_eq (Fintype.card_fin _)))

/-- Distinct p-ary coordinate vectors have distinct multiples of p modulo p². -/
private theorem scaled_injective (p : ℕ) (hp : 0<p) :
    Function.Injective (fun a : Fin p => ((p*a.val:ℕ):ZMod (p^2))) := by
  intro a b eq
  apply Fin.ext
  have small (x : Fin p) : p*x.val < p^2 := by rw [pow_two]; exact Nat.mul_lt_mul_of_pos_left x.isLt hp
  have := congrArg ZMod.val eq
  simp only [ZMod.val_natCast,Nat.mod_eq_of_lt (small _)] at this
  exact Nat.eq_of_mul_eq_mul_left hp this

/-- Section 2.1's rank-loss example. At modulus p², the inner dimension
required for p times the identity is at least half the size of the identity. -/
theorem scaled_identity_rank {p : ℕ} (hp : p.Prime) (m : ℕ) :
    m≤2*innerRank ((p:ZMod (p^2)) • (1 : Matrix (Fin m) (Fin m) (ZMod (p^2)))) := by
  letI : NeZero (p^2) := ⟨pow_ne_zero _ hp.ne_zero⟩
  let A := (p:ZMod (p^2)) • (1 : Matrix (Fin m) (Fin m) (ZMod (p^2)))
  obtain ⟨X,Y,eq⟩ := factorsThrough_innerRank A
  let v (x : Fin m → Fin p) (i : Fin m) : ZMod (p^2) := (x i).val
  let enc (x : Fin m → Fin p) := Y.mulVec (v x)
  have inj : Function.Injective enc := by
    intro x y same
    have eqxy := congrArg X.mulVec same
    change X.mulVec (Y.mulVec (v x))=X.mulVec (Y.mulVec (v y)) at eqxy
    rw [mulVec_mulVec,mulVec_mulVec,←eq] at eqxy
    funext i
    apply scaled_injective p hp.pos
    simpa [A,v,Matrix.smul_mulVec,Nat.cast_mul] using congrFun eqxy i
  have bound := Fintype.card_le_of_injective _ inj
  simp only [Fintype.card_fun,Fintype.card_fin,ZMod.card,←pow_mul] at bound
  exact (Nat.pow_le_pow_iff_right hp.one_lt).mp bound

theorem scaled_identity_mod_p {p : ℕ} (m : ℕ) :
    ((p:ZMod p) • (1 : Matrix (Fin m) (Fin m) (ZMod p)))=0 := by simp

/-- Singletons attain the prime-power cap in the introduction for every
ground-set size, including the empty ground set. -/
theorem prime_power_max {p a : ℕ} (hp : p.Prime) (ha : 0<a) (n : ℕ) :
    maxSize (p^a) n=n := by
  have facts := Nat.primeFactors_prime_pow ha.ne' hp
  apply Nat.le_antisymm
  · obtain ⟨F,h,eq⟩ := exists_maxSize (p^a) n
    rw [←eq]; simpa [facts] using trivial_bound (pow_pos hp.pos a) h
  · let F := (univ : Finset (Fin n)).image (fun i => ({i} : Finset (Fin n)))
    have odd : IsOddtown (p^a) F := by
      constructor
      · intro S hS; obtain ⟨i,_,rfl⟩ := mem_image.mp hS
        simpa using (show ¬p^a∣1 from fun div => (Nat.one_lt_pow ha.ne' hp.one_lt).not_ge
          (Nat.le_of_dvd Nat.zero_lt_one div))
      · intro S hS T hT ne
        obtain ⟨i,_,rfl⟩ := mem_image.mp hS
        obtain ⟨j,_,rfl⟩ := mem_image.mp hT
        have diff : i≠j := fun eq => ne (congrArg _ eq)
        simp [diff]
    simpa [F,card_image_of_injective _ Finset.singleton_injective] using le_maxSize odd

end
end Oddtown
