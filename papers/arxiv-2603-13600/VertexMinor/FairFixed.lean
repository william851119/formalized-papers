import VertexMinor.FairMasks
import VertexMinor.FairRealization

namespace VertexMinor.Fair
open Finset Matrix SimpleGraph CliquePowers.Entropy EvenDegeneracy.Random
open scoped Classical symmDiff
noncomputable section
variable {V U W : Type*} [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W]

theorem squared_coefficient (B : SimpleGraph W) (a : Pair U→F₂) (l : ℕ) (rank : 2*l≤graphRank (decode a)) :
    (∑X,(iidBits (1/2) (by norm_num) (by norm_num) (U×W)).mass X*(maskCoefficient (toggles B X) a)^2) ≤
      ((1+(1/2:ℝ)^l)/2)^Fintype.card W := by
  rw [mask_second_moment,←mask_distance (T:=W)]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  apply sum_le_sum
  intro S _
  apply sum_le_sum
  intro T _
  have count : (S ∆ T).card=(S\T).card+(T\S).card :=
    card_union_of_disjoint (Finset.disjoint_left.mpr (fun j h k=>(mem_sdiff.mp h).2 (mem_sdiff.mp k).1))
  rw [count]
  exact mask_correlation B S T a l rank

def lowFrequencies (U : Type*) [Fintype U] [DecidableEq U] : Finset (Pair U→F₂) :=
  univ.filter (fun a=>graphRank (decode a)<8)

theorem cross_failure (B : SimpleGraph W) :
    prob (iidBits (1/2) (by norm_num) (by norm_num) (U×W)) (fun X=>¬Function.Surjective (toggles B X)) ≤
      (Fintype.card (Pair U→F₂):ℝ) * ((lowFrequencies U).card*(3/4:ℝ)^Fintype.card W
        + Fintype.card (Pair U→F₂)*(17/32:ℝ)^Fintype.card W) := by
  apply (failure_bound _ (toggles B)).trans
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  let E (a : Pair U→F₂) := ∑X,(iidBits (1/2) (by norm_num) (by norm_num) (U×W)).mass X *
    (maskCoefficient (toggles B X) a)^2
  let lo : ℝ := (3/4:ℝ)^Fintype.card W
  let hi : ℝ := (17/32:ℝ)^Fintype.card W
  have bound (a : Pair U→F₂) (ha : a≠0) : E a ≤ (if a∈lowFrequencies U then lo else 0)+hi := by
    by_cases low : a∈lowFrequencies U
    · rw [if_pos low]
      have ne : decode a≠⊥ := by
        intro eq
        apply ha
        calc a = encode (decode a) := ((edgeCoordinates U).left_inv a).symm
             _ = encode (⊥ : SimpleGraph U) := congrArg encode eq
             _ = 0 := by funext e; simp [encode]
      have h := squared_coefficient B a 1 (by simpa using two_le_graphRank (decode a) ne)
      norm_num at h
      have nn : 0≤hi := by dsimp [hi]; positivity
      exact le_add_of_le_of_nonneg h nn
    · rw [if_neg low,zero_add]
      have rank : 8≤graphRank (decode a) := by simpa [lowFrequencies] using low
      have h := squared_coefficient B a 4 rank
      norm_num at h
      exact h
  calc ∑a∈univ.erase 0,E a ≤ ∑a∈univ.erase 0,((if a∈lowFrequencies U then lo else 0)+hi) :=
          sum_le_sum (fun a ha=>bound a (ne_of_mem_erase ha))
       _ ≤ ∑a,((if a∈lowFrequencies U then lo else 0)+hi) :=
          sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun a _ _=>by
            dsimp [lo,hi]; split <;> positivity)
       _ = _ := by simp [sum_add_distrib,lo,hi,nsmul_eq_mul]

theorem fixed_failure [Fintype V] [DecidableEq V] (e : U⊕W ≃ V) :
    prob (graphLaw V (1/2) (by norm_num) (by norm_num)) (fun G=>¬Realizes G (Blocks.left e)) ≤
      (Fintype.card (Pair U→F₂):ℝ) * ((lowFrequencies U).card*(3/4:ℝ)^Fintype.card W
        + Fintype.card (Pair U→F₂)*(17/32:ℝ)^Fintype.card W) := by
  let C := (Fintype.card (Pair U→F₂):ℝ) * ((lowFrequencies U).card*(3/4:ℝ)^Fintype.card W
        + Fintype.card (Pair U→F₂)*(17/32:ℝ)^Fintype.card W)
  rw [prob_indicator,Blocks.sum_graphLaw e]
  let gU := graphLaw U (1/2) (by norm_num) (by norm_num)
  let gW := graphLaw W (1/2) (by norm_num) (by norm_num)
  calc _ ≤ ∑A,gU.mass A*∑B,gW.mass B*C := by
          apply sum_le_sum
          intro A _
          apply mul_le_mul_of_nonneg_left _ (gU.nonneg A)
          apply sum_le_sum
          intro B _
          apply mul_le_mul_of_nonneg_left _ (gW.nonneg B)
          apply le_trans _ (cross_failure (U:=U) B)
          rw [←prob_indicator]
          apply prob_mono
          exact fun X h good=>h (realizes_of_surjective e A B X good)
       _ = _ := by rw [←sum_mul,gU.total,one_mul,←sum_mul,gW.total,one_mul]

end
end VertexMinor.Fair
