import SmallVC.UpperOptimization
import SmallVC.UpperRemainder

namespace SmallVC
open Finset
noncomputable section

/-- Combine the four estimates for the six parts, using the sunflower
multiplicity for the last part and Pascal's identity for the leading terms. -/
theorem upper_partition {n d : ℕ} (hd : 2 ≤ d) {F : Finset (Finset (Fin n))}
    {w : Finset (Fin n) → Finset (Fin n)} {J : Finset (Fin n)} (non : J.Nonempty)
    (uniform : Uniform F (d+1)) (largest : ∀ A ∈ F, LargestMissing F A (w A))
    {K C : ℝ} (c0 : 0 ≤ C)
    (c8 : ((3*(d-1)*(((d+3)*(d+1)+1)^(d+1)) : ℕ):ℝ) ≤ C)
    (one : ((partOne F w J d).card:ℝ) ≤ C*K)
    (two : ((partTwo F w J d ∪ partThree F w J d).card : ℝ) ≤
      (n-J.card).choose d + C*(K+Real.sqrt (K*(n:ℝ)^((d:ℝ)-1))+(n:ℝ)^((d:ℝ)-2)))
    (four : ((partFour F w J d ∪ partFive F w J d).card : ℝ) ≤
      (((J.card-1)*(n-J.card).choose (d-1):ℕ):ℝ) + C*K) :
    (F.card:ℝ) ≤ (n-1).choose d +
      3*C*(K+Real.sqrt (K*(n:ℝ)^((d:ℝ)-1))+(n:ℝ)^((d:ℝ)-2)+J.card^2*(n:ℝ)^((d:ℝ)-2)) := by
  have total := (Nat.cast_le (α:=ℝ)).mpr (card_partition F w J d)
  push_cast only [Nat.cast_add] at total
  have jn : J.card ≤ n := by simpa using (card_le_univ J)
  have leading := (Nat.cast_le (α:=ℝ)).mpr (upper_binomial (card_pos.mpr non) jn (by omega : 1≤d))
  rw [Nat.cast_add] at leading
  have small := (Nat.cast_le (α:=ℝ)).mpr (claim3_10 hd w J non uniform largest)
  set M := 3*(d-1)*(((d+3)*(d+1)+1)^(d+1))
  push_cast only [Nat.cast_mul,Nat.cast_pow] at small
  have e : (n:ℝ)^((d:ℝ)-2) = (n:ℝ)^(d-2) := by
    rw [←Real.rpow_natCast, Nat.cast_sub hd, Nat.cast_ofNat]
  rw [←e] at small
  have j0 : 0 ≤ (J.card:ℝ)^2*(n:ℝ)^((d:ℝ)-2) := by positivity
  have b := mul_le_mul_of_nonneg_right c8 j0
  have sq0 := Real.sqrt_nonneg (K*(n:ℝ)^((d:ℝ)-1))
  have exp0 : 0 ≤ (n:ℝ)^((d:ℝ)-2) := by positivity
  nlinarith only [total,leading,one,two,four,small,b,mul_nonneg c0 sq0,mul_nonneg c0 exp0,mul_nonneg c0 j0]

/-- The final step of Theorem 1.4, with the estimates for the dense
hypergraph and its groups as inputs. The constants are uniform in n and F. -/
theorem upper_of_partition_estimates {d : ℕ} (hd : 2 ≤ d) {c C : ℝ}
    (c1 : 1 ≤ c) (c0 : 0 < C)
    (c8 : ((3*(d-1)*(((d+3)*(d+1)+1)^(d+1)) : ℕ):ℝ) ≤ C)
    {N₀ : ℕ}
    (estimates : ∀ n : ℕ, N₀ ≤ n → ∀ s : ℕ, 1 ≤ s → 4*c*s ≤ n →
      ∀ F : Finset (Finset (Fin n)), Uniform F (d+1) → (n-1).choose d ≤ F.card →
      ∀ w : Finset (Fin n) → Finset (Fin n), (∀ A∈F, LargestMissing F A (w A)) →
      ∃ J : Finset (Fin n), J.Nonempty ∧ J.card ≤ c*s ∧ ∃ K : ℝ,
        0 ≤ K ∧ K ≤ C*upperScale d n s ∧
        ((partOne F w J d).card:ℝ) ≤ C*K ∧
        ((partTwo F w J d ∪ partThree F w J d).card : ℝ) ≤
          (n-J.card).choose d + C*(K+Real.sqrt (K*(n:ℝ)^((d:ℝ)-1))+(n:ℝ)^((d:ℝ)-2)) ∧
        ((partFour F w J d ∪ partFive F w J d).card : ℝ) ≤
          (((J.card-1)*(n-J.card).choose (d-1):ℕ):ℝ) + C*K) :
    ∃ A : ℝ, 0 < A ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∀ F : Finset (Finset (Fin n)), Uniform F (d+1) → F.vcDim ≤ d →
        (F.card:ℝ) ≤ (n-1).choose d + A*(n:ℝ)^upperExponent d := by
  obtain ⟨N₁,params⟩ := upper_parameter hd c c1
  let A := 3*C*(6*C + Real.sqrt (6*C) + 1 + 6*c^2)
  have pos : 0 < A := by dsimp [A]; positivity
  refine ⟨A,pos,max 1 (max N₀ N₁),?_⟩
  intro n hn F uniform dim
  by_cases many : (n-1).choose d ≤ F.card
  · obtain ⟨s,s1,admissible,low,high⟩ := params n (by omega)
    obtain ⟨w,largest⟩ := exists_witnesses uniform dim
    obtain ⟨J,non,jcap,K,_,kcap,one,two,four⟩ :=
      estimates n (by omega) s s1 admissible F uniform many w largest
    have bound := upper_partition hd non uniform largest c0.le c8 one two four
    have opt := upper_error hd (by exact_mod_cast (show 1≤n by omega)) c0.le
      (Nat.cast_nonneg J.card) jcap kcap low high
    have times := mul_le_mul_of_nonneg_left opt (show 0 ≤ 3*C by positivity)
    apply bound.trans
    apply add_le_add_right
    exact times.trans_eq (by dsimp [A]; ring)
  · apply (Nat.cast_le (α:=ℝ)).mpr (Nat.le_of_not_ge many) |>.trans
    exact le_add_of_nonneg_right (by positivity)

end
end SmallVC
