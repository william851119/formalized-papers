import EvenDegeneracy.Random.Transform

namespace EvenDegeneracy.Random
open Finset Real CliquePowers.Entropy
open scoped Classical
noncomputable section

/-- Lemma 3.7 in the reciprocal convention of Definition 3.4, for at least one summand. -/
theorem lemma3_7 {I : Type*} [Fintype I] [DecidableEq I] {p : ℝ} (hp : 0<p) (hq : p<1)
    (S : Finset I) (nonempty : S.Nonempty) (b : Bit) :
    let ε := exp (-2*S.card*pStar p)
    (1-ε)/2 ≤ prob (iidBits p hp.le hq.le I) (fun x=>(∑i∈S,x i)=b) ∧
    prob (iidBits p hp.le hq.le I) (fun x=>(∑i∈S,x i)=b) ≤ (1-ε)⁻¹/2 := by
  have low := lemma3_7_bounds hp.le hq.le S b
  let ε := exp (-2*S.card*pStar p)
  have sp : 0<pStar p := lt_min hp (sub_pos.mpr hq)
  have size : (0:ℝ)<S.card := by exact_mod_cast card_pos.mpr nonempty
  have es : ε<1 := exp_lt_one_iff.mpr (by nlinarith [mul_pos size sp])
  refine ⟨low.1,low.2.trans ((div_le_div_iff_of_pos_right (by norm_num : (0:ℝ)<2)).mpr ?_)⟩
  change 1+ε ≤ (1-ε)⁻¹
  rw [←one_div,le_div_iff₀ (sub_pos.mpr es)]
  nlinarith [sq_nonneg ε]

def PrintedTransformed {I : Type*} [DecidableEq I] {r : ℕ} (η : ℝ) (B : Fin r→Finset I) :=
  ∃ A, PrintedLayered η A ∧ ∃ T : (Fin r→Bit)≃ₗ[Bit](Fin r→Bit), ∀i,column B i=T (column A i)

/-- The identity transformation transports the printed counterexample to Corollary 3.12. -/
theorem not_printedTransformed_uniform :
    ∃ A : Fin 1 → Finset (Fin 1), PrintedTransformed 1 A ∧ exp (-1)<1 ∧
      ¬ UniformBits (exp (-1)) (push (iidBits (1/2) (by norm_num) (by norm_num) (Fin 1)) (parityVector A)) := by
  obtain ⟨A,printed,sm,bad⟩ := not_printedLayered_uniform
  exact ⟨A,⟨A,printed,LinearEquiv.refl _ _,fun _=>rfl⟩,sm,bad⟩

end
end EvenDegeneracy.Random
