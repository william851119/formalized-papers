import VertexMinor.MixingTheorem
import EvenDegeneracy.Random.Events

namespace VertexMinor.Mixing
open EvenDegeneracy.Random CliquePowers.Entropy Finset SimpleGraph Kernel Blocks
open scoped Classical
noncomputable section
variable {I V : Type*} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V] {s r : ℕ}

private theorem fair_mass (x : I→Bit) :
    (iidBits (1/2) (by norm_num) (by norm_num) I).mass x=1/(2:ℝ)^Fintype.card I := by
  have h (a : Bit) : bitMass (1/2) a=1/2 := by simp [bitMass]; norm_num
  simp only [iidBits,h,prod_const,card_univ,div_pow,one_pow]

/-- The one-sided event estimate with the factor one-half in total variation. -/
theorem event_fair_le (P : Law (I→Bit)) (E : (I→Bit)→Prop) :
    prob P E ≤ prob (iidBits (1/2) (by norm_num) (by norm_num) I) E + tvUniform P := by
  let Q := iidBits (1/2) (by norm_num) (by norm_num) I
  let δ (x : I→Bit) := P.mass x-Q.mass x
  have zero : ∑ x,δ x=0 := by simp [δ,sum_sub_distrib,P.total,Q.total]
  have localBound (x : I→Bit) : 2*(if E x then δ x else 0)-δ x≤|δ x| := by
    by_cases yes : E x <;> simp only [yes,if_true,if_false,mul_zero,zero_sub]
    · linarith [le_abs_self (δ x)]
    · exact neg_le_abs _
  have bound := sum_le_sum (s:=univ) (fun x _ => localBound x)
  rw [sum_sub_distrib,←mul_sum,zero,sub_zero] at bound
  have diff : prob P E-prob Q E=∑ x,if E x then δ x else 0 := by
    simp only [prob,←sum_sub_distrib]
    apply sum_congr rfl
    intro x _
    split_ifs <;> simp [δ]
  have norm : ∑ x,|δ x|=2*tvUniform P := by
    have h (x : I→Bit) : Q.mass x=1/(2:ℝ)^Fintype.card I := fair_mass _
    simp only [δ,h,tvUniform]
    ring
  change prob P E ≤ prob Q E + _
  rw [←diff,norm] at bound
  linarith

theorem lemma3_1_event (e : Fin s⊕Fin r ≃ V) {p : ℝ} (hp : 0≤p) (hq : p≤1)
    (small : (s:ℝ)≤(pStar p)^2*r/6) (E : SimpleGraph (Fin s)→Prop) :
    prob (graphLaw V p hp hq) (fun G => E ((atVertices G (pivotList (right e))).comap (left e))) ≤
      prob (graphLaw (Fin s) (1/2) (by norm_num) (by norm_num)) E + (2:ℝ)^(-((pStar p)^2*r/6)) := by
  let P := push (graphLaw V p hp hq) (finalBits e)
  have bound := event_fair_le P (fun x => E ((edgeCoordinates (Fin s)) x))
  have left : prob P (fun x => E ((edgeCoordinates (Fin s)) x)) =
      prob (graphLaw V p hp hq) (fun G => E ((atVertices G (pivotList (right e))).comap (left e))) := by
    dsimp only [P]
    rw [prob_after_push]
    congr 1
    funext G
    exact congrArg E ((edgeCoordinates (Fin s)).apply_symm_apply _)
  rw [left] at bound
  have fair : prob (graphLaw (Fin s) (1/2) (by norm_num) (by norm_num)) E =
      prob (iidBits (1/2) (by norm_num) (by norm_num) (Pair (Fin s)))
        (fun x => E ((edgeCoordinates (Fin s)) x)) := prob_after_push ..
  rw [fair]
  exact bound.trans (add_le_add_right (lemma3_1 e hp hq small) _)

end
end VertexMinor.Mixing
