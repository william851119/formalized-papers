import Oddtown.LowerProjectiveTensor
import Oddtown.LowerProjectiveScale

namespace Oddtown.ProjectiveBlock
open Finset
open scoped Classical
noncomputable section

variable {ℓ : ℕ} {i : ℓ.primeFactors} {R : ℝ}

private abbrev rootScale (i : ℓ.primeFactors) (R : ℝ) := R^(1/(Fintype.card (Other i):ℝ))

private theorem scale_pow (many : 2≤ℓ.primeFactors.card) (pos : 0≤R) :
    rootScale i R ^ Fintype.card (Other i) = R := by
  have ne : Fintype.card (Other i)≠0 := by rw [other_count]; omega
  exact (by rw [rootScale,one_div,Real.rpow_inv_natCast_pow pos ne])

private theorem scale_pow_erase (many : 2≤ℓ.primeFactors.card) (pos : 0≤R) :
    rootScale i R ^ (Fintype.card (Other i)-1) =
    R^(((ℓ.primeFactors.card:ℝ)-2)/((ℓ.primeFactors.card:ℝ)-1)) := by
  rw [rootScale,←Real.rpow_natCast,←Real.rpow_mul pos,other_count]
  congr 1
  rw [Nat.cast_sub (by omega : 1≤ℓ.primeFactors.card-1),Nat.cast_sub (by omega : 1≤ℓ.primeFactors.card),
    Nat.cast_one]
  ring

theorem block_order_bounds (many : 2≤ℓ.primeFactors.card) (pos : 0<R)
    (dims : Other i→ℕ)
    (low : ∀ j,rootScale i R/(q i j.1:ℝ)^2≤Fintype.card (Space i dims j))
    (high : ∀ j,(Fintype.card (Space i dims j):ℝ)≤rootScale i R) :
    ratio i*R ≤ Fintype.card ((j : Other i)→Space i dims j) ∧
    (Fintype.card ((j : Other i)→Space i dims j):ℝ) ≤ R := by
  let X := rootScale i R
  have nn : 0≤X := (Real.rpow_nonneg pos.le _)
  rw [Fintype.card_pi,Nat.cast_prod]
  refine ⟨?_,?_⟩
  · calc
      ratio i*R = ∏ j : Other i, X/(q i j.1:ℝ)^2 := by
        simp only [div_eq_mul_inv,prod_mul_distrib,prod_const,card_univ,X,scale_pow many pos.le,ratio,mul_comm]
      _ ≤ _ := prod_le_prod (fun _ _ => div_nonneg nn (sq_nonneg _)) (fun j _ => low j)
  · calc
      _ ≤ ∏ _j : Other i, X := prod_le_prod (fun _ _ => Nat.cast_nonneg _) (fun j _ => high j)
      _ = R := by simp only [prod_const,card_univ,X,scale_pow many pos.le]

def rankCoefficient (i t : ℓ.primeFactors) : ℝ := (extensionDegree i t:ℝ)^(blockDegree i t)

theorem block_rank_bound (many : 2≤ℓ.primeFactors.card) (pos : 0<R) (dims : Other i→ℕ)
    (high : ∀ j,(Fintype.card (Space i dims j):ℝ)≤rootScale i R)
    (log : ∀ j,(dims j:ℝ)≤log₂ R) (t : Other i) :
    (innerRank (block i dims (ZMod (primePower t.1))):ℝ) ≤ rankCoefficient i t.1 *
      R^(((ℓ.primeFactors.card:ℝ)-2)/((ℓ.primeFactors.card:ℝ)-1)) * (log₂ R)^(blockDegree i t.1) := by
  let D := blockDegree i t.1
  let X := rootScale i R
  have logPos : 0≤log₂ R := (Nat.cast_nonneg _).trans (log t)
  have lhs := block_rank dims t
  have step : (innerRank (block i dims (ZMod (primePower t.1))):ℝ) ≤
      ((dims t:ℝ)*(extensionDegree i t.1:ℝ))^D * ∏ j ∈ univ.erase t,(Fintype.card (Space i dims j):ℝ) := by
    exact_mod_cast lhs
  apply step.trans
  have rem : ∏ j ∈ univ.erase t,(Fintype.card (Space i dims j):ℝ) ≤ X^(Fintype.card (Other i)-1) := by
    calc _ ≤ ∏ _j ∈ univ.erase t, X := prod_le_prod (fun _ _ => Nat.cast_nonneg _) (fun j _ => high j)
         _ = _ := by simp [card_erase_of_mem]
  calc
    _ ≤ ((log₂ R)*(extensionDegree i t.1:ℝ))^D * X^(Fintype.card (Other i)-1) := by
      apply mul_le_mul _ rem (by positivity) (by positivity)
      exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right (log t) (Nat.cast_nonneg _)) D
    _ = _ := by rw [mul_pow,show X^(Fintype.card (Other i)-1)=_ from scale_pow_erase (i:=i) many pos.le]
                dsimp only [rankCoefficient,D]; ring

end
end Oddtown.ProjectiveBlock
