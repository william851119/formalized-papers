import EmptyBoxes.Rounding
import EmptyBoxes.PrimeBases
import Mathlib.Tactic.FinCases

namespace EmptyBoxes
open Finset
noncomputable section

-- The three bases printed for dimension three in Section 3.
private def primes : Fin 3→ℕ := ![7,11,13]
private def g : ℕ := 1001
private def s : ℕ := (g^9-1)/2
private theorem hp (i : Fin 3) : (primes i).Prime := by fin_cases i <;> decide
private theorem distinct : Function.Injective primes := by decide +revert

private def topPair : GoodPair primes (budget g s) where
  k := fun _ => 17
  a := fun i => primes i^17-1
  b := fun _ => 0
  c := fun _ => 1
  address i := Nat.sub_lt (pow_pos (hp i).pos _) (by decide)
  span _ := by decide
  top i := Nat.one_le_pow 3 _ (hp i).pos
  lower := by norm_num [Fin.prod_univ_succ,primes,budget,s,g]
  upper := by norm_num [Fin.prod_univ_succ,primes,budget,s,g]

private theorem topStep : topPair.step=g^17 := by
  norm_num [GoodPair.step,topPair,Fin.prod_univ_succ,primes,g]

private theorem topStart : topPair.start hp distinct=g^17-1 := by
  let z : Fin topPair.step := ⟨g^17-1,by rw [topStep]; decide⟩
  suffices topPair.startFin hp distinct=z from congrArg Fin.val this
  apply (residueEquiv (fun i => primes i^topPair.k i) (fun i => pow_pos (hp i).pos _)
    (primePowerCoprime hp distinct topPair.k)).injective
  funext i
  apply Fin.ext
  simp only [residueEquiv_apply]
  change topPair.start hp distinct % _ = (g^17-1) % _
  rw [GoodPair.start_mod]
  fin_cases i <;> norm_num [topPair,primes,g,reverseDigits]

/-- With a genuine good pair, the rounded offset can equal the rounded
step. Its negative-index window at zero has no unrounded counterpart. -/
theorem equal_rounded_endpoints :
    ∃ (p : Fin 3→ℕ) (prime : ∀ i, (p i).Prime) (inj : Function.Injective p)
      (scale : ℕ) (G : GoodPair p (budget (∏ i,p i) scale)),
      0<scale ∧ scale*roundedA (∏ i,p i) scale (G.start prime inj) =
        scale*roundedD scale G.step ∧
      (G.start prime inj:ℤ)-(G.step:ℤ) = -1 := by
  have product : ∏ i,primes i=g := by norm_num [Fin.prod_univ_succ,primes,g]
  refine ⟨primes,hp,distinct,s,?_⟩
  rw [product]
  refine ⟨topPair,by decide,?_⟩
  rw [topStart,topStep]
  norm_num [roundedA,roundedD,s,g]

def originalBase (d : ℕ) (i : Fin d) : ℕ := Nat.nth Nat.Prime (d+i.val)

private theorem original_three : originalBase 3=primes := by
  have fifth : Nat.nth Nat.Prime 5=13 := by
    have ord := Nat.nth_count (p:=Nat.Prime) (n:=13) (by decide)
    rwa [show Nat.count Nat.Prime 13=5 by decide] at ord
  funext i
  fin_cases i
  · exact Nat.nth_prime_three_eq_seven
  · exact Nat.nth_prime_four_eq_eleven
  · exact fifth

/-- The printed transfer implication with arbitrary *integer* indices,
for canonical cells with the volume bounds preceding Claim 3. -/
def PrintedTransfer : Prop :=
  ∀ (d : ℕ), 3≤d → ∀ (scale : ℕ), 0<scale →
    let p := originalBase d
    let γ := ∏ i,p i
    let n := budget γ scale
    ∀ (k a : Fin d→ℕ), (∀ i,a i<p i^k i) →
      let D := ∏ i,p i^k i
      ∀ A : ℕ, A<D → (∀ i, A%(p i^k i)=reverseDigits (p i) (k i) (a i)) →
       n≤D*γ^3 → D≤4*n → ∀ x j : ℤ, 0≤x → x<n*γ^4 →
       x≤(scale*roundedA γ scale A:ℤ)+j*(scale*roundedD scale D:ℤ) →
       (scale*roundedA γ scale A:ℤ)+j*(scale*roundedD scale D:ℤ)<x+n/(2*γ^3) →
       x≤(A:ℤ)+j*D ∧ (A:ℤ)+j*D<x+n/γ^3

theorem not_printedTransfer : ¬PrintedTransfer := by
  intro h
  have rule := h 3 (by decide) s (by decide)
  dsimp only at rule
  rw [original_three] at rule
  have product : ∏ i,primes i=g := by norm_num [Fin.prod_univ_succ,primes,g]
  rw [product] at rule
  have fail := rule topPair.k topPair.a topPair.address (topPair.start hp distinct)
    (topPair.start_lt hp distinct) (topPair.start_mod hp distinct)
  change _≤topPair.step*g^3 → topPair.step≤_ → _ at fail
  change ∀ (_ : budget g s≤topPair.step*g^3) (_ : topPair.step≤4*budget g s)
    (x j : ℤ), 0≤x → x<(budget g s:ℤ)*g^4 →
    x≤(s*roundedA g s (topPair.start hp distinct):ℤ)+j*(s*roundedD s topPair.step:ℤ) →
    (s*roundedA g s (topPair.start hp distinct):ℤ)+j*(s*roundedD s topPair.step:ℤ)<x+(budget g s:ℤ)/(2*g^3) →
    x≤(topPair.start hp distinct:ℤ)+j*topPair.step ∧
    (topPair.start hp distinct:ℤ)+j*topPair.step<x+(budget g s:ℤ)/g^3 at fail
  rw [topStart,topStep] at fail
  have result := fail (by decide) (by decide) 0 (-1) (by decide) (by decide) (by decide) (by decide)
  exact (by decide : ¬(0:ℤ)≤((g^17-1:ℕ):ℤ)+(-1)*(g^17:ℕ)) result.1

end
end EmptyBoxes
