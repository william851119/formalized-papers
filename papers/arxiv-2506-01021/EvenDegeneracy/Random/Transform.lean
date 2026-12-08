import EvenDegeneracy.Random.Layered

namespace EvenDegeneracy.Random
open Finset Real CliquePowers.Entropy
open scoped Classical
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I] {r : ℕ}

def column (A : Fin r → Finset I) (i : I) (j : Fin r) : Bit := if i∈A j then 1 else 0

theorem parityVector_eq_sum (A : Fin r → Finset I) (x : I→Bit) :
    parityVector A x=∑i,x i • column A i := by
  funext j
  simp [parityVector,Finset.sum_apply,column,Pi.smul_apply,smul_eq_mul,mul_ite,sum_ite_mem]

/-- Observation 3.10. Changing the basis of the row space transports every parity event. -/
theorem observation3_10 (A B : Fin r → Finset I)
    (T : (Fin r → Bit) ≃ₗ[Bit] (Fin r → Bit))
    (cols : ∀i,column B i=T (column A i)) (x : I→Bit) (s : Fin r→Bit) :
    parityVector A x=s ↔ parityVector B x=T s := by
  have id : parityVector B x=T (parityVector A x) := by
    simp only [parityVector_eq_sum,cols,map_sum,map_smul]
  rw [id,T.injective.eq_iff]

/-- Definition 3.11 with the corrected terminal condition of Definition 3.8. -/
def Transformed (η : ℝ) (B : Fin r → Finset I) :=
  ∃ A, Layered η A ∧ ∃ T : (Fin r → Bit) ≃ₗ[Bit] (Fin r → Bit), ∀i,column B i=T (column A i)

theorem corollary3_12 {p η : ℝ} (hp : 0≤p) (hq : p≤1) (B : Fin r→Finset I)
    (transformed : Transformed η B) (small : (r:ℝ)*exp (-2*η*pStar p)<1) :
    UniformBits (r*exp (-2*η*pStar p)) (push (iidBits p hp hq I) (parityVector B)) := by
  obtain ⟨A,layer,T,cols⟩ := transformed
  intro s
  have bound := lemma3_9 hp hq A layer small (T.symm s)
  rw [prob_push] at bound ⊢
  have eq : (fun x=>parityVector B x=s) = (fun x=>parityVector A x=T.symm s) := by
    funext x
    simpa using propext (observation3_10 A B T cols x (T.symm s)).symm
  rwa [eq]

/-- The index range as printed in Definition 3.8. -/
def PrintedLayered (η : ℝ) (A : Fin r → Finset I) := ∀ j : Fin r, j.val+1<r →
  η≤((A j \ (univ.filter (j<·)).biUnion A).card : ℝ)

/-- Under the printed terminal convention the one-row estimate of Lemma 3.9 fails. -/
theorem not_printedLayered_uniform :
    ∃ A : Fin 1 → Finset (Fin 1), PrintedLayered 1 A ∧ exp (-1)<1 ∧
      ¬ UniformBits (exp (-1)) (push (iidBits (1/2) (by norm_num) (by norm_num) (Fin 1)) (parityVector A)) := by
  let A : Fin 1 → Finset (Fin 1) := fun _=>∅
  have small : exp (-1)<1 := exp_lt_one_iff.mpr (by norm_num)
  refine ⟨A,fun j h=>by omega,small,fun h=>?_⟩
  have low := (h (fun _=>1)).1
  rw [prob_push] at low
  have impossible (x : Fin 1 → Bit) : parityVector A x≠fun _=>1 := by
    intro eq
    simpa [parityVector,A] using congrFun eq 0
  simp [impossible,prob] at low
  linarith

end
end EvenDegeneracy.Random
