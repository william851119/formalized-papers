import NearlyEven.RateCorners

namespace NearlyEven.RateCorners
open Finset EvenDegeneracy.Random
open scoped Classical
noncomputable section

/-- Expressions of length at most k over a finite set, starting at e. -/
private def values (op : ℝ→ℝ→ℝ) (e : ℝ) (A : Finset ℝ) : ℕ→Finset ℝ
  | 0 => {e}
  | k+1 => let prev := values op e A k; prev∪image₂ op A prev

private theorem values_mono (op : ℝ→ℝ→ℝ) (e : ℝ) (A : Finset ℝ) :
    Monotone (values op e A) := monotone_nat_of_le_succ (fun _=>subset_union_left)

private theorem prod_mem {I : Type*} (S : Finset I) (f : I→ℝ) (A : Finset ℝ) (h : ∀i∈S,f i∈A) :
    (∏i∈S,f i) ∈ values (·*·) 1 A S.card := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [values]
  | @insert i S newi ih =>
    rw [prod_insert newi,card_insert_of_notMem newi]
    exact mem_union_right _ (mem_image₂.mpr ⟨_,h i (mem_insert_self ..),_,ih (fun j hj=>h j (mem_insert_of_mem hj)),rfl⟩)

private theorem sum_mem {I : Type*} (S : Finset I) (f : I→ℝ) (A : Finset ℝ) (h : ∀i∈S,f i∈A) :
    (∑i∈S,f i) ∈ values (·+·) 0 A S.card := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [values]
  | @insert i S newi ih =>
    rw [sum_insert newi,card_insert_of_notMem newi]
    exact mem_union_right _ (mem_image₂.mpr ⟨_,h i (mem_insert_self ..),_,ih (fun j hj=>h j (mem_insert_of_mem hj)),rfl⟩)

def possibleScores (p : ℝ) (k : ℕ) : Finset ℝ :=
  values (·+·) 0 (insert 0 (values (·*·) 1 {p,1-p} k)) (2^k)

/-- With at most k sampled bits, endpoint-rate probabilities lie in a finite
set independent of all vertex labels, edges and events. -/
theorem score_mem {I : Type*} [Fintype I] [DecidableEq I] (p : ℝ) {k : ℕ} (bound : Fintype.card I≤k)
    (θ : I→ℝ) (ends : ∀i,θ i=p ∨ θ i=1-p) (E : (I→Bit)→Prop) : score θ E∈possibleScores p k := by
  let A : Finset ℝ := {p,1-p}
  have atom (ω : I→Bit) : (∏i,bitMass (θ i) (ω i)) ∈ values (·*·) 1 A k := by
    apply values_mono _ _ _ (by simpa using bound : (univ : Finset I).card≤k)
    apply prod_mem
    intro i _
    rcases ends i with h|h <;> by_cases z : ω i=0 <;> simp [h,z,bitMass,A]
  have size : (univ : Finset (I→Bit)).card≤2^k := by
    simp only [card_univ,Fintype.card_fun,Bit,ZMod.card]
    exact Nat.pow_le_pow_right (by decide) bound
  apply values_mono _ _ _ size
  apply sum_mem
  intro ω _
  by_cases h : E ω
  · exact (if_pos h).symm ▸ mem_insert_of_mem (atom ω)
  · simp [h]

end
end NearlyEven.RateCorners
