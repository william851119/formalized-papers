import EvenDegeneracy.Random.Product
import EvenDegeneracy.Random.Events

namespace EvenDegeneracy.Random
open Finset CliquePowers.Entropy
open scoped Classical
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- An event that admits one completion of at most |T| edge indicators for every assignment
elsewhere has probability at least the smaller Bernoulli atom raised to |T|. -/
theorem lower_of_completions {p : ℝ} (hp : 0≤p) (hq : p≤1) (T : Finset I) (E : (I→Bit)→Prop)
    (fill : ∀v,∃u,E (merge T u v)) : (pStar p)^T.card≤prob (iidBits p hp hq I) E := by
  have star : 0≤pStar p := le_min hp (sub_nonneg.mpr hq)
  let P := iidBits p hp hq (↥T)
  let Q := iidBits p hp hq {i : I // i∉T}
  have atom (u : ↥T→Bit) : (pStar p)^T.card≤P.mass u := by
    have b (z : Bit) : pStar p≤bitMass p z := by
      dsimp [bitMass]
      split <;> first | exact min_le_right .. | exact min_le_left ..
    simpa only [P,iidBits,prod_const,Finset.univ_eq_attach,card_attach] using
      prod_le_prod (s:=univ) (fun (_ : ↥T) _=>star) (fun i _=>b (u i))
  rw [prob_indicator,iid_split p hp hq T]
  calc
    _ = ∑v,Q.mass v*(pStar p)^T.card := by rw [←sum_mul,Q.total,one_mul]
    _ ≤ _ := by
      apply sum_le_sum
      intro v _
      apply mul_le_mul_of_nonneg_left _ (Q.nonneg v)
      obtain ⟨u,h⟩ := fill v
      have le := single_le_sum (f:=fun w : ↥T→Bit=>P.mass w*(if E (merge T w v) then 1 else 0))
        (s:=univ) (fun w _=>mul_nonneg (P.nonneg w) (by split <;> norm_num)) (mem_univ u)
      simp only [h,if_true,mul_one] at le
      exact (atom u).trans le

end
end EvenDegeneracy.Random
