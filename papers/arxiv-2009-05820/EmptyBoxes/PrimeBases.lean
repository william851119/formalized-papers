import EmptyBoxes.Basic
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Choose.Central
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace EmptyBoxes
open Finset Nat
noncomputable section

/-- The prime powers occurring in a central binomial coefficient are
at most 2m. Their product gives a lower bound on the number of primes. -/
private theorem central_prime_count (m : ℕ) (hm : 0<m) :
    centralBinom m ≤ (2*m)^primeCounting (2*m) := by
  let f (q : ℕ) := q^(centralBinom m).factorization q
  have prod : ∏ q∈primesLE (2*m), f q = centralBinom m := by
    change ∏ q∈(range (2*m+1)).filter Nat.Prime, f q = _
    rw [prod_filter_of_ne (fun q _ h => ?_)]
    · exact prod_pow_factorization_centralBinom m
    · contrapose! h
      simp [f,factorization_eq_zero_of_not_prime _ h]
  rw [←prod,←primesLE_card_eq_primeCounting,←prod_const]
  exact prod_le_prod' (fun q _ => Nat.pow_factorization_choose_le (k:=m) (p:=q) (by omega))

private theorem large_prime_count {d : ℕ} (hd : 13≤d) : 2*d≤primeCounting (d^3) := by
  let m := 6*d^2+1
  have hm : 4≤m := by dsimp [m]; nlinarith only [hd,sq_nonneg (d:ℤ)]
  have size : 2*m≤d^3 := by
    dsimp [m]
    nlinarith only [Nat.mul_le_mul_right (d^2) hd,hd,Nat.one_le_pow 2 d (by omega)]
  have binom : 2^m<centralBinom m := by
    have strict := four_pow_lt_mul_centralBinom m hm
    have h : (2^m)*(2^m)<2^m*centralBinom m := by
      calc _ = 4^m := by rw [←mul_pow]; norm_num
           _ < _ := strict.trans_le (Nat.mul_le_mul_right _ m.lt_two_pow_self.le)
    exact Nat.lt_of_mul_lt_mul_left h
  by_contra! small
  have high := central_prime_count m (by omega)
  have card := (monotone_primeCounting size).trans small.le
  have h : centralBinom m≤2^(6*d^2) := by
    calc _ ≤ (2*m)^primeCounting (2*m) := high
         _ ≤ (d^3)^(2*d) := (Nat.pow_le_pow_left size _).trans
           (Nat.pow_le_pow_right (by positivity) card)
         _ ≤ ((2^d)^3)^(2*d) := Nat.pow_le_pow_left (Nat.pow_le_pow_left d.lt_two_pow_self.le _) _
         _ = _ := by rw [←pow_mul,←pow_mul]; congr 1; ring
  exact (binom.trans_le h).not_ge (Nat.pow_le_pow_right (by decide) (show 6*d^2≤m by dsimp [m]; omega))

set_option maxRecDepth 12000 in
private theorem prime_count_cube {d : ℕ} (hd : 3≤d) : 2*d≤primeCounting (d^3) := by
  by_cases large : 13≤d
  · exact large_prime_count large
  by_cases small : d≤4
  · have fixed : 8≤primeCounting 27 := by decide
    exact (show 2*d≤8 by omega).trans (fixed.trans (monotone_primeCounting (Nat.pow_le_pow_left hd 3)))
  · have fixed : 24≤primeCounting 125 := by decide
    exact (show 2*d≤24 by omega).trans (fixed.trans (monotone_primeCounting
      (Nat.pow_le_pow_left (show 5≤d by omega) 3)))

/-- The paper's prime bases with the smallest three replaced in
dimension three so the separated shifts used in Claim 8 remain distinct. -/
def basePrime (d : ℕ) (i : Fin d) : ℕ :=
  nth Nat.Prime ((if d=3 then d+1 else d)+i.val)

theorem basePrime_prime (d : ℕ) (i : Fin d) : Nat.Prime (basePrime d i) :=
  prime_nth_prime _

theorem basePrime_injective (d : ℕ) : Function.Injective (basePrime d) := by
  intro i j h
  exact Fin.ext (Nat.add_left_cancel ((nth_strictMono infinite_setOf_prime).injective h))

private theorem nth_odd_gap {d : ℕ} (hd : 4≤d) : 2*d+1<nth Nat.Prime d := by
  induction d,hd using Nat.le_induction with
  | base => rw [nth_prime_four_eq_eleven]; decide
  | succ d hd ih =>
    have step := nth_strictMono infinite_setOf_prime (Nat.lt_succ_self d)
    change nth Nat.Prime d<nth Nat.Prime (d+1) at step
    have hp := (prime_nth_prime d).odd_of_ne_two (by omega)
    have hq := (prime_nth_prime (d+1)).odd_of_ne_two (by omega)
    obtain ⟨k,hk⟩ := hp
    obtain ⟨l,hl⟩ := hq
    change nth Nat.Prime d=2*k+1 at hk
    change nth Nat.Prime (d+1)=2*l+1 at hl
    omega

theorem basePrime_large {d : ℕ} (hd : 3≤d) (i : Fin d) : 2*d+1<basePrime d i := by
  by_cases three : d=3
  · subst d
    simp only [basePrime,if_true]
    exact lt_of_lt_of_le (show 2*3+1<nth Nat.Prime (3+1) by rw [nth_prime_four_eq_eleven]; decide)
      ((nth_strictMono infinite_setOf_prime).monotone (Nat.le_add_right _ _))
  · simp only [basePrime,if_neg three]
    exact (nth_odd_gap (by omega : 4≤d)).trans_le
      ((nth_strictMono infinite_setOf_prime).monotone (Nat.le_add_right _ _))

theorem basePrime_le_cube {d : ℕ} (hd : 3≤d) (i : Fin d) : basePrime d i≤d^3 := by
  apply Nat.le_of_lt_succ
  apply nth_lt_of_lt_count
  change (if d=3 then d+1 else d)+i.val < primeCounting (d^3)
  by_cases h : d=3
  · subst d
    simp only [if_true]
    have fixed : 7≤primeCounting (3^3) := by decide
    omega
  · simp only [if_neg h]
    exact lt_of_lt_of_le (by omega) (prime_count_cube hd)

end
end EmptyBoxes
