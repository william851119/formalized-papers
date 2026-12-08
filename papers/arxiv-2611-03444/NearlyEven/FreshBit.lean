import NearlyEven.BitProduct

namespace NearlyEven
open Finset EvenDegeneracy.Random CliquePowers.Entropy
open scoped Classical
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]

def fill (i : I) (b : Bit) (v : {j : I // j≠i} → Bit) :=
  (Equiv.funSplitAt i Bit).symm (b,v)

omit [Fintype I] in
@[simp] theorem fill_here (i : I) (b : Bit) (v : {j : I // j≠i} → Bit) : fill i b v i=b := by
  simp [fill,Equiv.funSplitAt,Equiv.piSplitAt]

omit [Fintype I] in
theorem fill_there (i : I) (b : Bit) (v : {j : I // j≠i} → Bit) {j : I} (h : j≠i) :
    fill i b v j=v ⟨j,h⟩ := by simp [fill,Equiv.funSplitAt,Equiv.piSplitAt,h]

def outsideWeight (θ : I→ℝ) (i : I) (v : {j : I // j≠i} → Bit) :=
  ∏j∈univ.erase i,bitMass (θ j) (fill i 0 v j)

theorem outside_nonneg (θ : I→ℝ) (lo : ∀ i,0≤θ i) (hi : ∀ i,θ i≤1) (i : I) (v : {j : I // j≠i}→Bit) :
    0≤outsideWeight θ i v := by
  apply prod_nonneg
  intro j _
  unfold bitMass
  split <;> first | exact sub_nonneg.mpr (hi j) | exact lo j

theorem bitPi_split_at (θ : I→ℝ) (lo : ∀ i,0≤θ i) (hi : ∀ i,θ i≤1) (i : I) (f : (I→Bit)→ℝ) :
    (∑ ω,(bitPi θ lo hi).mass ω*f ω) =
    ∑v,outsideWeight θ i v*((1-θ i)*f (fill i 0 v)+θ i*f (fill i 1 v)) := by
  let e := Equiv.funSplitAt i Bit
  rw [←e.symm.sum_comp (fun ω=>(bitPi θ lo hi).mass ω*f ω),Fintype.sum_prod_type,sum_comm]
  apply sum_congr rfl
  intro v _
  have factor (b : Bit) : (bitPi θ lo hi).mass (fill i b v) = bitMass (θ i) b * outsideWeight θ i v := by
    change (∏j,bitMass (θ j) (fill i b v j))=_
    rw [←mul_prod_erase univ (fun j=>bitMass (θ j) (fill i b v j)) (mem_univ i),fill_here]
    congr 1
    unfold outsideWeight
    apply prod_congr rfl
    intro j hj
    rw [fill_there i b v (mem_erase.mp hj).1,fill_there i 0 v (mem_erase.mp hj).1]
  change (∑ b,(bitPi θ lo hi).mass (fill i b v)*f (fill i b v))=_
  rw [bit_sum,factor,factor]
  simp [bitMass]; ring

/-- On any earlier event independent of coordinate i, accepting at most
one of its two possible values costs a factor at most 1−q. -/
theorem restricted_bit_event (θ : I→ℝ) (lo : ∀ i,0≤θ i) (hi : ∀ i,θ i≤1) (i : I)
    {q : ℝ} (biasLo : q≤θ i) (biasHi : θ i≤1-q) (prior hit : (I→Bit)→Prop)
    (fixed : ∀ v, prior (fill i 0 v) ↔ prior (fill i 1 v))
    (unique : ∀ v, ¬(hit (fill i 0 v) ∧ hit (fill i 1 v))) :
    prob (bitPi θ lo hi) (fun ω=>prior ω ∧ hit ω) ≤ (1-q)*prob (bitPi θ lo hi) prior := by
  rw [prob_indicator,prob_indicator,bitPi_split_at,bitPi_split_at,mul_sum]
  apply sum_le_sum
  intro v _
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (outside_nonneg θ lo hi i v)
  by_cases p : prior (fill i 0 v)
  · have p' := (fixed v).mp p
    by_cases a : hit (fill i 0 v)
    · have b : ¬hit (fill i 1 v) := fun h=>unique v ⟨a,h⟩
      simp [p,p',a,b]; linarith
    · by_cases b : hit (fill i 1 v) <;> simp [p,p',a,b] <;> linarith [lo i]
  · have p' : ¬prior (fill i 1 v) := fun h=>p ((fixed v).mpr h)
    simp [p,p']

end
end NearlyEven
