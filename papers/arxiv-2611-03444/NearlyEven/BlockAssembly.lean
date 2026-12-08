import NearlyEven.BlockEvents
import NearlyEven.PrivateBlocks
import EvenDegeneracy.Random.Failure
import EvenDegeneracy.Random.Events

namespace NearlyEven
open Finset EvenDegeneracy.Random CliquePowers.Entropy
open scoped Classical
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I] {b : ℕ}

def sliceLaw (θ : I→ℝ) (lo : ∀i,0≤θ i) (hi : ∀i,θ i≤1) (T : Finset I) :=
  bitPi (fun i:↥T=>θ i) (fun i=>lo i) (fun i=>hi i)

def SliceCap (θ : I→ℝ) (lo : ∀i,0≤θ i) (hi : ∀i,θ i≤1) (T : Finset I)
    (E : (I→Bit)→Prop) (f : ℝ) := ∀v : {i : I // i∉T}→Bit,
    prob (sliceLaw θ lo hi T) (fun u=>E (merge T u v))≤f

omit [Fintype I] in
theorem slice_not {θ : I→ℝ} {lo : ∀i,0≤θ i} {hi : ∀i,θ i≤1} {T : Finset I}
    {E : (I→Bit)→Prop} {f : ℝ} (cap : SliceCap θ lo hi T E f) (v : {i : I // i∉T}→Bit) :
    1-f ≤ prob (sliceLaw θ lo hi T) (fun u=>¬E (merge T u v)) := by
  rw [prob_compl]; linarith [cap v]

private theorem row_conjunction (θ : I→ℝ) (lo : ∀i,0≤θ i) (hi : ∀i,θ i≤1) (T : Finset I)
    (E O : (I→Bit)→Prop) (dep : Depends (univ\T) O) :
    let P := bitPi θ lo hi
    let Q := bitPi (fun i:{i:I // i∉T}=>θ i) (fun i=>lo i) (fun i=>hi i)
    prob P (fun x=>E x ∧ O x) = ∑v,Q.mass v * (if O (merge T (fun _=>0) v) then
      prob (sliceLaw θ lo hi T) (fun u=>E (merge T u v)) else 0) := by
  intro P Q
  rw [prob_indicator,bitPi_split]
  apply sum_congr rfl
  intro v _
  congr 1
  have h (u : ↥T→Bit) : O (merge T u v) ↔ O (merge T (fun _=>0) v) :=
    dep _ _ (fun i hi=>by simp [merge,(mem_sdiff.mp hi).2])
  by_cases o : O (merge T (fun _=>0) v)
  · rw [if_pos o,prob_indicator]
    simp only [h,o,and_true]
    rfl
  · simp only [h,o,and_false,if_false,mul_zero,sum_const_zero]

private theorem row_outside (θ : I→ℝ) (lo : ∀i,0≤θ i) (hi : ∀i,θ i≤1) (T : Finset I)
    (O : (I→Bit)→Prop) (dep : Depends (univ\T) O) :
    let Q := bitPi (fun i:{i:I // i∉T}=>θ i) (fun i=>lo i) (fun i=>hi i)
    prob (bitPi θ lo hi) O = ∑v,Q.mass v*(if O (merge T (fun _=>0) v) then 1 else 0) := by
  simpa only [true_and,prob_true] using row_conjunction θ lo hi T (fun _=>True) O dep

private theorem row_cap (θ : I→ℝ) (lo : ∀i,0≤θ i) (hi : ∀i,θ i≤1) (T : Finset I)
    (E O : (I→Bit)→Prop) (dep : Depends (univ\T) O) {f : ℝ} (cap : SliceCap θ lo hi T E f) :
    prob (bitPi θ lo hi) (fun x=>E x ∧ O x) ≤ f*prob (bitPi θ lo hi) O := by
  rw [row_conjunction θ lo hi T E O dep,row_outside θ lo hi T O dep,mul_sum]
  apply sum_le_sum
  intro v _
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (Law.nonneg ..)
  split <;> simp_all [cap v]

private theorem row_floor (θ : I→ℝ) (lo : ∀i,0≤θ i) (hi : ∀i,θ i≤1) (T : Finset I)
    (E O : (I→Bit)→Prop) (dep : Depends (univ\T) O) {f : ℝ} (cap : SliceCap θ lo hi T E f) :
    (1-f)*prob (bitPi θ lo hi) O ≤ prob (bitPi θ lo hi) (fun x=>¬E x ∧ O x) := by
  rw [row_conjunction θ lo hi T (fun x=>¬E x) O dep,row_outside θ lo hi T O dep,mul_sum]
  apply sum_le_sum
  intro v _
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (Law.nonneg ..)
  split <;> simp_all [slice_not cap v]

theorem product_cap (θ : I→ℝ) (lo : ∀i,0≤θ i) (hi : ∀i,θ i≤1) (T : Fin b→Finset I)
    (E : Fin b→(I→Bit)→Prop) (apart : ∀i j,i≠j→Depends (univ\T i) (E j))
    {f : ℝ} (zero : 0≤f) (cap : ∀i,SliceCap θ lo hi (T i) (E i) f) :
    prob (bitPi θ lo hi) (fun x=>∀i,E i x) ≤ f^b := by
  have aux (S : Finset (Fin b)) : prob (bitPi θ lo hi) (fun x=>∀i∈S,E i x)≤f^S.card := by
    induction S using Finset.induction_on with
    | empty => simp [prob_true]
    | @insert i S ne ih =>
      have loc : Depends (univ\T i) (fun x=>∀j∈S,E j x) := by
        intro x y same
        exact forall_congr' (fun j=>forall_congr' (fun hj=>
          apart i j (fun h=>ne (h ▸ hj)) x y same))
      have bound := row_cap θ lo hi (T i) (E i) (fun x=>∀j∈S,E j x) loc (cap i)
      simp only [forall_mem_insert,card_insert_of_notMem ne,pow_succ']
      exact bound.trans (mul_le_mul_of_nonneg_left ih zero)
  simpa only [mem_univ,forall_const,card_univ,Fintype.card_fin] using aux univ

theorem block_assembly (θ : I→ℝ) (lo : ∀i,0≤θ i) (hi : ∀i,θ i≤1)
    (T : Fin b→Finset I) (E D : Fin b→(I→Bit)→Prop) (fail : (I→Bit)→Prop)
    (i₀ : Fin b) {f ε : ℝ} (zero : 0≤f) (one : f≤1)
    (step : ∀ω,fail ω → ∀i,D i ω ∨ E i ω)
    (apart : ∀i j,i≠j→Depends (univ\T i) (E j)) (cap : ∀i,SliceCap θ lo hi (T i) (E i) f)
    (scan : Depends (univ\T i₀) (D i₀)) (cost : ∑i,prob (bitPi θ lo hi) (D i) ≤ ε) :
    prob (bitPi θ lo hi) fail≤f^b+ε ∧ (1-f)*(1-ε)≤1-prob (bitPi θ lo hi) fail := by
  let P := bitPi θ lo hi
  let A (x : I→Bit) := ∀i,E i x
  let B (x : I→Bit) := ∃i,D i x
  have dom : ∀x,fail x→A x ∨ B x := by
    intro x h
    by_cases sx : B x
    · exact Or.inr sx
    · exact Or.inl (fun i=>(step x h i).resolve_left (fun hit=>sx ⟨i,hit⟩))
  have pair : prob P (fun x=>A x ∨ B x)≤prob P A+prob P B := by
    unfold prob
    rw [←sum_add_distrib]
    exact sum_le_sum (fun x _=>by by_cases h:A x <;> by_cases h':B x <;> simp [h,h',P.nonneg])
  constructor
  · exact (prob_mono P _ _ dom).trans (pair.trans (add_le_add (product_cap _ _ _ T E apart zero cap)
      ((prob_union_le P D).trans cost)))
  · have d := (single_le_sum (f:=fun i=>prob P (D i)) (fun i _=>prob_nonneg ..) (mem_univ i₀)).trans cost
    have comp : Depends (univ\T i₀) (fun x=>¬D i₀ x) := fun x y h=>not_congr (scan x y h)
    have lower := row_floor θ lo hi (T i₀) (E i₀) (fun x=>¬D i₀ x) comp (cap i₀)
    have inc := prob_mono P _ (fun x=>¬fail x) (fun x (h : ¬E i₀ x ∧ ¬D i₀ x) hf=>(step x hf i₀).elim h.2 h.1)
    rw [prob_compl] at lower inc
    exact (mul_le_mul_of_nonneg_left (by linarith : 1-ε≤1-prob P (D i₀)) (sub_nonneg.mpr one)).trans
      (lower.trans inc)

end
end NearlyEven
