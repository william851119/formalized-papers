import GraphPolyNormal.Factors

namespace GraphPolyNormal
open Polynomial Finset Filter Asymptotics
noncomputable section

def nonzeroCount (P : ℝ[X]) := P.natDegree-P.rootMultiplicity 0

theorem variance_of_factors {d : ℕ→ℕ} (r : (n:ℕ)→Fin (d n)→ℝ)
    (positive : ∀n i,0≤r n i)
    (lengths : Tendsto (fun n=>(positiveFactors (r n)).card) atTop atTop)
    (product : ∃c:ℝ,0<c ∧ ∀ᶠ n in atTop,c≤∏i∈positiveFactors (r n),r n i)
    (small : (fun n=>∑i,r n i) =o[atTop] (fun n=>((positiveFactors (r n)).card:ℝ)^2)) :
    Tendsto (fun n=>∑i,r n i/(1+r n i)^2) atTop atTop := by
  have total (n) : ∑i∈positiveFactors (r n),r n i=∑i,r n i := by
    apply sum_subset (subset_univ _)
    intro i _ hi
    simpa [positiveFactors] using hi
  have l := lemma2_1 (fun n=>positiveFactors (r n)) r (fun n i hi=>
    (positive n i).lt_of_ne' (mem_filter.mp hi).2) lengths product (by simpa only [total] using small)
  refine l.congr (fun n=>?_ )
  apply sum_subset (subset_univ _)
  intro i _ hi
  have zero : r n i=0 := by simpa [positiveFactors] using hi
  simp [zero]

private theorem count_grows (s : ℕ→ℕ) (x : ℕ→ℝ) (low : ∀ᶠ n in atTop,1≤x n)
    (small : x =o[atTop] (fun n=>(s n:ℝ)^2)) : Tendsto s atTop atTop := by
  apply tendsto_atTop.mpr
  intro B
  let M := ((B:ℝ)+1)^2
  have mp : 0<M := by dsimp [M]; positivity
  filter_upwards [low,small.bound (show 0<1/M from one_div_pos.mpr mp)] with n pos h
  change ‖x n‖ ≤ 1/M*‖(s n:ℝ)^2‖ at h
  rw [Real.norm_eq_abs,abs_of_nonneg (zero_le_one.trans pos),Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)] at h
  by_contra! z
  have strict : (s n:ℝ)<(B:ℝ)+1 := by exact_mod_cast (show s n<B+1 by omega)
  have less := pow_lt_pow_left₀ strict (Nat.cast_nonneg _) (by norm_num : 2≠0)
  change (s n:ℝ)^2<M at less
  nlinarith only [mul_lt_mul_of_pos_left less (one_div_pos.mpr mp),one_div_mul_cancel mp.ne',pos,h]

theorem monic_factorization {P : ℝ[X]} (monic : P.Monic) (split : P.Splits) :
    P=∏i,(X+C (rootRow P i)) := by
  simpa only [monic.leadingCoeff,C_1,one_mul] using real_factorization split

/-- The next coefficient is the sum of positive root magnitudes. Their
product is the lowest nonzero coefficient and hence at least one. -/
theorem monic_variance (P : ℕ→ℝ[X]) (monic : ∀n,(P n).Monic) (split : ∀n,(P n).Splits)
    (natural : ∀n k,∃a:ℕ,(P n).coeff k=a) (live : ∀ᶠ n in atTop,0<nonzeroCount (P n))
    (small : (fun n=>(P n).nextCoeff) =o[atTop] (fun n=>(nonzeroCount (P n):ℝ)^2)) :
    Tendsto (fun n=>∑i,rootRow (P n) i/(1+rootRow (P n) i)^2) atTop atTop := by
  let r n := rootRow (P n)
  let A n := positiveFactors (r n)
  have fac (n) := monic_factorization (monic n) (split n)
  have nn (n k) : 0≤(P n).coeff k := by obtain ⟨a,h⟩ := natural n k; rw [h]; positivity
  have pos (n i) : 0≤r n i := nonneg_rootRow (monic n).ne_zero (nn n) i
  have count (n) : nonzeroCount (P n)=(A n).card := by
    have eq := factor_count (r n)
    change (∏i,(X+C (r n i):ℝ[X])).natDegree-(∏i,(X+C (r n i):ℝ[X])).rootMultiplicity 0=_ at eq
    rwa [←fac n] at eq
  have sum (n) : (P n).nextCoeff=∑i,r n i := congrArg nextCoeff (fac n) |>.trans (factor_next _)
  have low (n) : 1≤∏i∈A n,r n i := by
    have h := factor_nonzero_product (r n)
    rw [←fac n] at h
    obtain ⟨a,eq⟩ := natural n _
    rw [eq] at h
    have p : 0<∏i∈A n,r n i := prod_pos (fun i hi=>(pos n i).lt_of_ne' (mem_filter.mp hi).2)
    rw [←h] at p ⊢
    exact_mod_cast (show 1≤a from Nat.cast_pos.mp p)
  have lowSum : ∀ᶠ n in atTop,1≤(P n).nextCoeff := by
    filter_upwards [live] with n hn
    have ne := card_pos.mp (count n ▸ hn)
    obtain ⟨i,hi⟩ := ne
    have sp : 0<∑i,r n i := sum_pos' (fun j _=>pos n j) ⟨i,mem_univ _,(pos n i).lt_of_ne' (mem_filter.mp hi).2⟩
    have deg : (P n).natDegree≠0 := fun e=>by simp [nonzeroCount,e] at hn
    obtain ⟨a,h⟩ := natural n ((P n).natDegree-1)
    have key : (P n).nextCoeff=(a:ℝ) := by simpa [nextCoeff,deg] using h
    rw [←sum n,key] at sp
    rw [key]
    exact_mod_cast (show 1≤a from Nat.cast_pos.mp sp)
  apply variance_of_factors r pos
  · simpa only [count,A] using count_grows _ _ lowSum small
  · exact ⟨1,zero_lt_one,Eventually.of_forall low⟩
  · simpa only [sum,count,A] using small

end
end GraphPolyNormal
