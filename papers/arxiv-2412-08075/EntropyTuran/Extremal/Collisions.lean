import EntropyTuran.Extremal.Averages

namespace EntropyTuran.Extremal
open Finset Function
open scoped Classical
noncomputable section

variable {I V X : Type*} [Fintype I] [DecidableEq I] [Fintype V] [Fintype X]

omit [Fintype I] [DecidableEq I] in
theorem mean_sum {S : Finset I} (f : X → I → ℝ) :
    mean (fun x=>∑ i∈S,f x i) = ∑i∈S,mean (fun x=>f x i) := by
  simp only [mean,div_eq_mul_inv,←sum_mul]
  rw [sum_comm]

theorem mean_const [Nonempty X] (c : ℝ) : mean (fun _ : X=>c)=c := by
  have size : (Fintype.card X:ℝ)≠0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp [mean,nsmul_eq_mul,mul_div_cancel_left₀ c size]

theorem collision_pair [Nonempty V] (i j : I) (ne : i≠j) :
    mean (fun x : I → V=>if x i=x j then (1:ℝ) else 0) = (Fintype.card V:ℝ)⁻¹ := by
  let eqv := Equiv.piSplitAt i (fun _ : I=>V)
  let test (p : V × ({l : I // l≠i} → V)) : ℝ := if p.1=p.2 ⟨j,ne.symm⟩ then 1 else 0
  rw [show (fun x : I → V=>if x i=x j then (1:ℝ) else 0) = fun x=>test (eqv x) from rfl,
    mean_equiv eqv test,mean_pair, mean_swap (fun v rest=>test (v,rest))]
  have val (r : {l : I // l≠i} → V) : mean (fun v=>test (v,r))=(Fintype.card V:ℝ)⁻¹ := by
    simp [test,mean]
  simp only [val,mean_const]

def repeats (x : I → V) : ℝ := if Injective x then 0 else 1

/-- A uniform sample with replacement has a repeated vertex with probability
at most the number of ordered pairs of positions divided by the alphabet size. -/
theorem collision_bound [Nonempty V] :
    mean (repeats (I:=I) (V:=V)) ≤ (Fintype.card I:ℝ)^2 / Fintype.card V := by
  let pair (x : I → V) (i j : I) : ℝ := if i≠j ∧ x i=x j then 1 else 0
  have nn (x : I → V) (i j : I) : 0≤pair x i j := by simp [pair]; split <;> norm_num
  have union (x : I → V) : repeats x ≤ ∑ i,∑ j,pair x i j := by
    by_cases inj : Injective x
    · simp only [repeats,if_pos inj]
      exact sum_nonneg (fun i _=>sum_nonneg (fun j _=>nn ..))
    · obtain ⟨i,j,eq,ne⟩ : ∃i j,x i=x j ∧ i≠j := by simpa [Injective] using inj
      have one : repeats x=pair x i j := by simp [repeats,pair,inj,ne,eq]
      rw [one]
      exact (single_le_sum (fun j _=>nn x i j) (mem_univ j)).trans
        (single_le_sum (fun a _=>sum_nonneg (fun b _=>nn x a b)) (mem_univ i))
  have piece (i j : I) : mean (fun x : I → V=>pair x i j)≤(Fintype.card V:ℝ)⁻¹ := by
    by_cases same : i=j
    · simp [pair,same,mean]
    · simpa only [pair,same,ne_eq,not_false_eq_true,true_and] using (collision_pair (V:=V) i j same).le
  calc
    _ ≤ mean (fun x=>∑ i,∑ j,pair x i j) := mean_mono union
    _ = ∑i,∑ j,mean (fun x=>pair x i j) := by simp_rw [mean_sum]
    _ ≤ ∑ _ : I,∑ _ : I,(Fintype.card V:ℝ)⁻¹ := sum_le_sum (fun i _=>sum_le_sum (fun j _=>piece i j))
    _ = _ := by simp [nsmul_eq_mul,pow_two,div_eq_mul_inv,mul_assoc]

end
end EntropyTuran.Extremal
