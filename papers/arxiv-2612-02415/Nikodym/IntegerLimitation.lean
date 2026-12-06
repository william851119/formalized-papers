import Nikodym.IntegerPaley

/-! The size limitation of the integer construction in §3.1, given the external
power-saving theorem on integer sets quoted there. -/

namespace Nikodym
variable {q : ℕ} [Fact q.Prime]

/-- The lift of the first coordinate and the square-difference-free label determine
the point. This gives a matching upper bound of the same order as the construction's
square-root factor. -/
theorem intPaley_ncard_upper (I : Set ℤ) (finite : I.Finite) :
    ((intPaleyPoints q I).ncard:ℝ) ≤ (Real.sqrt q+1)*I.ncard := by
  classical
  let P := intPaleyPoints q I
  let L : ℤ := ⌊Real.sqrt q/10⌋
  let S := Finset.Icc (-L) L
  letI := finite.fintype
  choose x y rx ry bound _good label using fun p : P ↦ p.property
  have xin (p : P) : x p ∈ S := by
    have pair := abs_le.mp (bound p)
    have neg : -x p ≤ L := Int.le_floor.mpr (by push_cast; linarith [pair.1])
    exact Finset.mem_Icc.mpr ⟨by omega,Int.le_floor.mpr pair.2⟩
  let key (p : P) : S × I := (⟨x p,xin p⟩, ⟨2*y p-x p^2,label p⟩)
  have inj : Function.Injective key := by
    intro p p' he
    have hx : x p = x p' := congrArg (fun z : S × I ↦ z.1.val) he
    have hc : 2*y p-x p^2 = 2*y p'-x p'^2 := congrArg (fun z : S × I ↦ z.2.val) he
    rw [hx] at hc
    have hy : y p = y p' := by omega
    apply Subtype.ext
    funext j
    fin_cases j
    · exact (rx p).symm.trans ((congrArg (fun z : ℤ ↦ (z:ZMod q)) hx).trans (rx p'))
    · exact (ry p).symm.trans ((congrArg (fun z : ℤ ↦ (z:ZMod q)) hy).trans (ry p'))
  have count := Nat.card_le_card_of_injective key inj
  rw [Nat.card_prod,Nat.card_eq_fintype_card (α:=S), Fintype.card_coe,Int.card_Icc] at count
  have posL : 0 ≤ L := Int.floor_nonneg.mpr (by positivity)
  have len : (((L+1- -L).toNat:ℕ):ℝ) = 2*(L:ℝ)+1 := by
    rw [← Int.cast_natCast (R:=ℝ),Int.toNat_of_nonneg (by omega)]
    push_cast
    ring
  have high : (L:ℝ) ≤ Real.sqrt q/10 := Int.floor_le _
  calc
    ((intPaleyPoints q I).ncard:ℝ) ≤ (((L+1- -L).toNat:ℕ):ℝ)*I.ncard := by exact_mod_cast count
    _ ≤ _ := by
      rw [len]
      exact mul_le_mul_of_nonneg_right (by linarith [Real.sqrt_nonneg (q:ℝ)]) (Nat.cast_nonneg _)

/-- The outside integer-set saving c gives precisely the saving c from the
exponent three halves for this particular matching construction. -/
theorem intPaley_power_saving (I : Set ℤ) (finite : I.Finite) (c C : ℝ)
    (density : (I.ncard:ℝ) ≤ C*(q:ℝ)^(1-c)) :
    ((intPaleyPoints q I).ncard:ℝ) ≤ (2*C)*(q:ℝ)^(3/2-c) := by
  have q1 : (1:ℝ) ≤ q := by exact_mod_cast (Fact.out (p:=q.Prime)).one_le
  have qp : 0 < (q:ℝ) := by linarith
  have root : 1 ≤ Real.sqrt q := (Real.le_sqrt zero_le_one qp.le).mpr (by simpa using q1)
  calc
    _ ≤ (Real.sqrt q+1)*I.ncard := intPaley_ncard_upper I finite
    _ ≤ (2*Real.sqrt q)*(C*(q:ℝ)^(1-c)) := mul_le_mul (by linarith) density (Nat.cast_nonneg _) (by positivity)
    _ = _ := by
      rw [Real.sqrt_eq_rpow,show (3/2-c:ℝ) = 1/2+(1-c) by ring,Real.rpow_add qp]
      ring

end Nikodym
