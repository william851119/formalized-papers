import NearlyEven.Instance

namespace NearlyEven.RateCorners
open Finset EvenDegeneracy.Random
open scoped Classical
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]

def score (θ : I→ℝ) (E : (I→Bit)→Prop) : ℝ := ∑ω,if E ω then ∏i,bitMass (θ i) (ω i) else 0

private theorem atom_update (θ : I→ℝ) (i : I) (t : ℝ) (ω : I→Bit) :
    (∏j,bitMass (Function.update θ i t j) (ω j))=
      (∏j∈univ.erase i,bitMass (θ j) (ω j))*bitMass t (ω i) := by
  rw [←prod_erase_mul univ _ (mem_univ i),Function.update_self]
  congr 1
  exact prod_congr rfl (fun j hj=>by rw [Function.update_of_ne (mem_erase.mp hj).1])

private theorem score_update (θ : I→ℝ) (E : (I→Bit)→Prop) (i : I) (t : ℝ) :
    score (Function.update θ i t) E=(1-t)*score (Function.update θ i 0) E+
      t*score (Function.update θ i 1) E := by
  unfold score
  rw [mul_sum,mul_sum,←sum_add_distrib]
  apply sum_congr rfl
  intro ω _
  by_cases e : E ω
  · simp only [e,if_true]
    rw [atom_update θ i t ω,atom_update θ i 0 ω,atom_update θ i 1 ω]
    by_cases z : ω i=0 <;> simp [bitMass,z] <;> ring
  · simp [e]

/-- Each coordinate of a product Bernoulli probability can be moved to an
interval endpoint without decreasing the probability of the fixed event. -/
theorem improve (E : (I→Bit)→Prop) (S : Finset I) (θ : I→ℝ) {a b : ℝ}
    (valid : ∀i∈S,a≤θ i ∧ θ i≤b) : ∃ρ : I→ℝ,
      (∀i∉S,ρ i=θ i) ∧ (∀i∈S,ρ i=a ∨ ρ i=b) ∧ score θ E≤score ρ E := by
  induction S using Finset.induction_on with
  | empty => exact ⟨θ,fun _ _=>rfl,by simp,le_rfl⟩
  | @insert i S fresh ih =>
    obtain ⟨ρ,off,ends,better⟩ := ih (fun j hj=>valid j (mem_insert_of_mem hj))
    have bounds := valid i (mem_insert_self ..)
    rw [←off i fresh] at bounds
    let Z := score (Function.update ρ i 0) E
    let O := score (Function.update ρ i 1) E
    have at_rate : score ρ E=(1-ρ i)*Z+ρ i*O := by
      simpa [Z,O] using score_update ρ E i (ρ i)
    have pick : ∃t,(t=a ∨ t=b) ∧ score ρ E≤score (Function.update ρ i t) E := by
      by_cases increasing : Z≤O
      · refine ⟨b,Or.inr rfl,?_⟩
        rw [at_rate,score_update]
        change _≤(1-b)*Z+b*O
        nlinarith [mul_nonneg (sub_nonneg.mpr bounds.2) (sub_nonneg.mpr increasing)]
      · refine ⟨a,Or.inl rfl,?_⟩
        rw [at_rate,score_update]
        change _≤(1-a)*Z+a*O
        nlinarith [mul_nonneg (sub_nonneg.mpr bounds.1) (sub_nonneg.mpr (le_of_not_ge increasing))]
    obtain ⟨t,endpoint,tBound⟩ := pick
    refine ⟨Function.update ρ i t,?_,?_,better.trans tBound⟩
    · intro j hj
      have ji : j≠i := fun e=>hj (mem_insert.mpr (Or.inl e))
      have js : j∉S := fun h=>hj (mem_insert_of_mem h)
      rw [Function.update_of_ne ji,off j js]
    · intro j hj
      rcases mem_insert.mp hj with rfl|mem
      · simpa using endpoint
      · have ji : j≠i := by rintro rfl; exact fresh mem
        rw [Function.update_of_ne ji]
        exact ends j mem

end
end NearlyEven.RateCorners
