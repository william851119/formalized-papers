import SmallVC.DenseTransversal
import SmallVC.FirstPart
import SmallVC.FourthFifth
import SmallVC.UpperPartThree
import SmallVC.UpperConclusion

namespace SmallVC
open Finset
noncomputable section

/-- Theorem 1.4. The constant and the threshold depend on d alone. -/
theorem theorem1_4 (d : ℕ) (hd : 2≤d) :
    ∃ A : ℝ, 0<A ∧ ∃ N : ℕ, ∀ n : ℕ, N≤n →
      ∀ F : Finset (Finset (Fin n)), Uniform F (d+1) → F.vcDim ≤ d →
        (F.card:ℝ) ≤ (n-1).choose d + A*(n:ℝ)^((d:ℝ)-1-1/(4*d-2)) := by
  obtain ⟨c,C₄,c1,pos,dense⟩ := dense_transversal d hd
  let M := ((d+3)*(d+1)+1)^(d+1)
  let C₆ : ℝ := 4*d*M
  let C₇ : ℝ := d*(M:ℝ)*(4*d+2^(d+1)+1)
  let C₈ : ℝ := (3*(d-1)*M:ℕ)
  let C₉ : ℝ := 4*d
  let C := max (max C₄ C₈) (max C₆ (max C₇ C₉))
  have c4 : C₄ ≤ C := (le_max_left ..).trans (le_max_left ..)
  have c8 : C₈ ≤ C := (le_max_right ..).trans (le_max_left ..)
  have c6 : C₆ ≤ C := (le_max_left ..).trans (le_max_right ..)
  have c7 : C₇ ≤ C := ((le_max_left ..).trans (le_max_right ..)).trans (le_max_right ..)
  have c9 : C₉ ≤ C := ((le_max_right ..).trans (le_max_right ..)).trans (le_max_right ..)
  apply upper_of_partition_estimates hd c1 (pos.trans_le c4) c8 (N₀:=404*d)
  intro n large s s1 admissible F uniform many w largest
  have sN : s≤n := by
    have study : (s:ℝ) ≤ 4*c*s := by
      calc (s:ℝ) = 1*s := (one_mul _).symm
           _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    exact_mod_cast study.trans admissible
  obtain ⟨J,non,jcap,K,k0,kcap,edges⟩ := dense s s1 sN F w uniform largest many
  have small : 4*J.card≤n := by
    exact_mod_cast (show (4:ℝ)*J.card ≤ n by
      calc _ ≤ 4*(c*s) := mul_le_mul_of_nonneg_left jcap (by norm_num)
           _ = _ := (mul_assoc ..).symm
           _ ≤ _ := admissible)
  have scale : 0 ≤ upperScale d n s := by unfold upperScale; positivity
  refine ⟨J,non,jcap,K,k0,kcap.trans (mul_le_mul_of_nonneg_right c4 scale),?_,?_,?_⟩
  · apply (claim3_7 w J (by omega) large small uniform largest edges).trans
    calc _ = C₆*K := by dsimp [C₆,M]; ring
         _ ≤ _ := mul_le_mul_of_nonneg_right c6 k0
  · apply (claim3_8 hd large small uniform largest k0 edges).trans
    apply add_le_add_right
    exact mul_le_mul_of_nonneg_right c7 (by positivity)
  · apply (claim3_9 w J (by omega) large non small uniform (fun A h => (largest A h).1) edges).trans
    apply add_le_add_right
    exact mul_le_mul_of_nonneg_right c9 k0

end
end SmallVC
