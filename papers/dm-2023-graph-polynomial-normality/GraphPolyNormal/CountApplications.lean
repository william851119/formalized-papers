import GraphPolyNormal.ClawRoots
import GraphPolyNormal.Criteria

namespace GraphPolyNormal
open Finset SimpleGraph Polynomial Filter Asymptotics
open scoped Classical
noncomputable section

private theorem degree_grows (d f : ℕ→ℕ) (live : ∀ᶠ n in atTop,0<d n) (le : ∀n,d n≤f n)
    (small : (fun n=>(f n:ℝ)) =o[atTop] (fun n=>(d n:ℝ)^2)) : Tendsto d atTop atTop := by
  apply tendsto_atTop.mpr
  intro k
  filter_upwards [isLittleO_iff_nat_mul_le.mp small k,live] with n h pos
  simp only [Real.norm_of_nonneg (Nat.cast_nonneg _),Real.norm_of_nonneg (sq_nonneg _)] at h
  have ld : (k:ℝ)*(d n:ℝ)≤(d n:ℝ)^2 :=
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (le n)) (Nat.cast_nonneg k)).trans h
  rw [pow_two] at ld
  exact_mod_cast (le_of_mul_le_mul_right ld (Nat.cast_pos.mpr pos))

private theorem indep_le_card {W : Type*} [Fintype W] (H : SimpleGraph W) :
    H.indepNum≤Fintype.card W := by
  obtain ⟨T,_,card⟩ := exists_isNIndepSet_indepNum (G:=H)
  rw [←card]
  exact T.card_le_univ

variable {V : ℕ→Type*} [∀n,Fintype (V n)] [∀n,DecidableEq (V n)] (G : ∀n,SimpleGraph (V n))

theorem theorem3_3 (split : ∀n,(independencePolynomial (G n)).Splits)
    (live : ∀ᶠ n in atTop,0<(G n).indepNum)
    (small : (fun n=>(Fintype.card (V n):ℝ)) =o[atTop] (fun n=>((G n).indepNum:ℝ)^2)) :
    Normal (fun n=>independencePolynomial (G n)) := by
  apply theorem3_1 _ (fun _=>independence_zero _) (fun n k=>⟨_,independence_coeff (G n) k⟩) split
  · simpa only [independence_degree] using degree_grows _ _ live (fun n=>indep_le_card (G n)) small
  · simpa only [independence_degree,independence_one] using small

theorem theorem3_4 (split : ∀n,(cliquePolynomial (G n)).Splits)
    (live : ∀ᶠ n in atTop,0<(G n).cliqueNum)
    (small : (fun n=>(Fintype.card (V n):ℝ)) =o[atTop] (fun n=>((G n).cliqueNum:ℝ)^2)) :
    Normal (fun n=>cliquePolynomial (G n)) :=
  theorem3_3 (fun n=>(G n)ᶜ) split (by simpa only [indepNum_compl] using live)
    (by simpa only [indepNum_compl] using small)

theorem theorem3_2 (live : ∀ᶠ n in atTop,0<matchingNumber (G n))
    (small : (fun n=>((G n).edgeFinset.card:ℝ)) =o[atTop] (fun n=>(matchingNumber (G n):ℝ)^2)) :
    Normal (fun n=>matchingPolynomial (G n)) :=
  theorem3_3 (fun n=>(G n).lineGraph) (fun n=>lemma3_1 (G n)) live
    (by simpa only [matchingNumber,←edgeFinset_card] using small)

theorem corollary3_1 (live : ∀ᶠ n in atTop,0<matchingNumber (G n))
    (linear : (fun n=>(Fintype.card (V n):ℝ)) =O[atTop] (fun n=>(matchingNumber (G n):ℝ)))
    (sparse : (fun n=>((G n).edgeFinset.card:ℝ)) =o[atTop] (fun n=>(Fintype.card (V n):ℝ)^2)) :
    Normal (fun n=>matchingPolynomial (G n)) := theorem3_2 G live (sparse.trans_isBigO (linear.pow 2))

theorem remark3_2 (claw : ∀n,ClawFree (G n)) (live : ∀ᶠ n in atTop,0<(G n).indepNum)
    (small : (fun n=>(Fintype.card (V n):ℝ)) =o[atTop] (fun n=>((G n).indepNum:ℝ)^2)) :
    Normal (fun n=>independencePolynomial (G n)) :=
  theorem3_3 G (fun n=>independence_splits (claw n)) live small

theorem remark3_3 (claw : ∀n,ClawFree (G n)ᶜ) (live : ∀ᶠ n in atTop,0<(G n).cliqueNum)
    (small : (fun n=>(Fintype.card (V n):ℝ)) =o[atTop] (fun n=>((G n).cliqueNum:ℝ)^2)) :
    Normal (fun n=>cliquePolynomial (G n)) :=
  theorem3_4 G (fun n=>independence_splits (claw n)) live small

end
end GraphPolyNormal
