import VertexMinor.Gram
import VertexMinor.QuadraticBound
import VertexMinor.Fourier
import VertexMinor.RankCount

namespace VertexMinor
open Finset Matrix EvenDegeneracy.Random CliquePowers.Entropy
open scoped Matrix Classical Kronecker
noncomputable section
variable {U R : Type*} [Fintype U] [Fintype R] [DecidableEq U] [DecidableEq R]

/-- The character of a fixed translate has the same absolute mean. -/
theorem fourier_shift {I Ω : Type*} [Fintype I] [DecidableEq I] [Fintype Ω]
    (P : Law Ω) (g : Ω→I→Bit) (c : I→Bit) (S : Finset I) :
    |fourier (push P (fun x=>c+g x)) S| = |fourier (push P g) S| := by
  simp only [fourier,push_expect,Pi.add_apply,sum_add_distrib,character_add]
  have eq (x) : P.mass x*(character (∑ i∈S,c i)*character (∑i∈S,g x i)) =
      character (∑i∈S,c i)*(P.mass x*character (∑i∈S,g x i)) := by ring
  simp_rw [eq,←mul_sum,abs_mul]
  rcases bit_cases (∑i∈S,c i) with h|h <;> norm_num [character,h]

/-- The integer-exponent estimate in the proof of Claim 3.4. -/
theorem claim3_4_floor {p : ℝ} (hp : 0≤p) (hq : p≤1) (M : Matrix R R Bit) (symm : M.IsSymm)
    (unit : IsUnit M) (S : Finset (Pair U)) :
    |fourier (push (iidBits p hp hq (U×R)) (gramBit M)) S| ≤
      (1-2*(pStar p)^2)^((Fintype.card R*graphRank (maskGraph S))/6) := by
  have h := lemma2_1 hp hq _ _ (gram_polar M symm S)
  rw [rank_kronecker,M.rank_of_isUnit unit,Nat.mul_comm] at h
  simpa only [fourier,push_expect,bias,graphRank] using h

theorem rank_floor_decay {p : ℝ} (hp : 0≤p) (hq : p≤1) (k : ℕ) :
    (1-2*(pStar p)^2)^(k/6) ≤ (1-2*(pStar p)^2)^((k:ℝ)/6-1) := by
  rw [←Real.rpow_natCast]
  have low : 0≤pStar p := le_min hp (by linarith)
  have half : pStar p≤1/2 := by dsimp [pStar]; rcases le_total p (1-p) with h|h <;> simp [h] <;> linarith
  apply Real.rpow_le_rpow_of_exponent_ge (by nlinarith [mul_nonneg low (sub_nonneg.mpr half)])
    (by nlinarith [sq_nonneg (pStar p)])
  let a := k
  have h : a≤6*(a/6)+6 := by omega
  have hh : (a:ℝ)≤6*(a/6:ℕ)+6 := by exact_mod_cast h
  dsimp only [a] at hh
  linarith

/-- Claim 3.4 in the printed real-exponent form. -/
theorem claim3_4 {p : ℝ} (hp : 0≤p) (hq : p≤1) (M : Matrix R R Bit) (symm : M.IsSymm)
    (unit : IsUnit M) (S : Finset (Pair U)) :
    |fourier (push (iidBits p hp hq (U×R)) (gramBit M)) S| ≤
      (1-2*(pStar p)^2)^((Fintype.card R:ℝ)*(graphRank (maskGraph S):ℝ)/6-1) := by
  apply (claim3_4_floor hp hq M symm unit S).trans
  simpa using rank_floor_decay hp hq (Fintype.card R*graphRank (maskGraph S))

end
end VertexMinor
