import VertexMinor.ColumnExposure
import VertexMinor.FreshEdges
import Mathlib.LinearAlgebra.Matrix.Rank

namespace VertexMinor.Bipartite
set_option backward.isDefEq.respectTransparency false
open EvenDegeneracy.Random Matrix Finset Module CliquePowers.Entropy
open scoped Classical
noncomputable section

/-- The probability estimate used to answer Question 4.1, exposing one vector at a time. -/
theorem rank_probability {r γ : ℕ} (lt : γ<r) {p : ℝ} (hp : 0≤p) (hq : p≤1) :
    prob (iidBits p hp hq (Fin r×Fin r)) (fun z=>Matrix.rank (Function.curry z)≤γ) ≤
      r*(1-pStar p)^(r-γ)/(r-γ:ℝ) := by
  let Q := independentBlocks (fun _:Fin r=>iidBits p hp hq (Fin r))
  have dim (A : Matrix (Fin r) (Fin r) Bit) : Module.finrank Bit (columnSpan A)=A.rank := by
    rw [←Matrix.rank_transpose A,Matrix.rank_eq_finrank_span_cols]
    rfl
  let E (A : Fin r → Fin r → Bit) := Matrix.rank A≤γ
  change prob _ (fun z=>E (Function.curry z))≤_
  have law : push (iidBits p hp hq (Fin r×Fin r)) Function.curry=Q := FreshEdges.rows_law hp hq
  rw [←prob_after_push,law]
  apply (le_div_iff₀ (by exact sub_pos.mpr (by exact_mod_cast lt) : (0:ℝ)<r-γ)).mpr
  have each (A : Fin r → Fin r → Bit) :
      (@ite ℝ (E A) (Classical.propDecidable _) (Q.mass A) 0)*(r-γ:ℝ) ≤ Q.mass A*(dependentUntil γ A:ℝ) := by
    by_cases yes : E A
    · rw [if_pos yes]
      apply mul_le_mul_of_nonneg_left _ (Q.nonneg A)
      have le : finrank Bit (columnSpan A)≤γ := (dim A).trans_le yes
      have cert := stopped_certificate A le
      have h : r≤γ+dependentUntil γ A := by omega
      exact sub_le_iff_le_add'.mpr (by exact_mod_cast h)
    · rw [if_neg yes,zero_mul]; exact mul_nonneg (Q.nonneg A) (Nat.cast_nonneg _)
  rw [prob,sum_mul]
  apply (sum_le_sum (s:=univ) fun A _=>each A).trans
  have bound := dependent_expectation (I:=Fin r) hp hq r γ
  simpa only [Fintype.card_fin] using bound

theorem rank_half {t : ℕ} (ht : 0<t) {p : ℝ} (hp : 0≤p) (hq : p≤1) :
    prob (iidBits p hp hq (Fin (2*t)×Fin (2*t)))
      (fun z=>Matrix.rank (Function.curry z)<t) ≤ 2*(1-pStar p)^t := by
  apply (prob_mono _ _ (fun z=>Matrix.rank (Function.curry z)≤t) (fun z h=>Nat.le_of_lt h)).trans
  have b := rank_probability (r:=2*t) (γ:=t) (by omega) hp hq
  rw [show 2*t-t=t by omega] at b
  push_cast at b
  have pos : (0:ℝ)<t := by exact_mod_cast ht
  apply b.trans
  rw [div_le_iff₀ (by linarith : 0<2*(t:ℝ)-t)]
  linarith only [show 2*(t:ℝ)*(1-pStar p)^t=2*(1-pStar p)^t*(2*(t:ℝ)-t) by ring]

end
end VertexMinor.Bipartite
