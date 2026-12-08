import TightJoints.WeightedStatement
import TightJoints.Varieties.IncidenceCounterexample

namespace TightJoints.Varieties
open Multiplicity SetTheory Curves Finset Real
open scoped Classical
noncomputable section
variable {r : ℕ} {k m : Fin r→ℕ} {K P L : Type} [Field K] [Fintype P] [Fintype L]

/-- Summing the selected incidence counts in class i counts mᵢ marks at
each joint. -/
theorem marked_count_class (color : L→Fin r) (marks : P→Finset L)
    (h : ∀p i,((marks p).filter (fun l => color l=i)).card=m i) (i : Fin r) :
    (∑l∈univ.filter (fun l=>color l=i),markedCount marks l)=m i*Fintype.card P := by
  have count (l : L) : markedCount marks l=∑p:P,if l∈marks p then 1 else 0 := by
    simp [markedCount]
  rw [sum_congr rfl (fun l _ => count l),sum_comm]
  have localcount (p : P) : (∑l∈univ.filter (fun l=>color l=i),if l∈marks p then 1 else 0)=m i := by
    have eql : (univ.filter (fun l=>color l=i)).filter (fun l=>l∈marks p)=
        (marks p).filter (fun l=>color l=i) := by ext l; simp [and_comm]
    simpa only [sum_boole,Nat.cast_id,eql] using (h p i)
  simp [localcount,Nat.mul_comm]

private theorem scale (k m : Fin r→ℕ) (large : 1<order m) (mp : ∀i,0<m i) {J : ℝ} (jp : 0<J) :
    sharpConstant (dimension k m) (order m) k m *
      (∏i,((m i:ℝ)*J)^(m i))^(((order m:ℝ)-1)⁻¹) =
    (((((dimension k m).factorial:ℝ)*J)/(∏i,((k i).factorial:ℝ)^(m i)))^(((order m:ℝ)-1)⁻¹))*J := by
  let F : ℝ := (dimension k m).factorial
  let A := ∏ i,(m i:ℝ)^(m i)
  let B := ∏ i,((k i).factorial:ℝ)^(m i)
  let s := order m
  let a := ((s:ℝ)-1)⁻¹
  have fp : 0<F := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have ap : 0<A := prod_pos (fun i _=>pow_pos (Nat.cast_pos.mpr (mp i)) _)
  have bp : 0<B := prod_pos (fun _ _=>pow_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) _)
  have e : ∏i,((m i:ℝ)*J)^(m i)=A*J^s := by simp [A,s,order,mul_pow,prod_mul_distrib,prod_pow_eq_pow_sum]
  rw [e,sharpConstant,prod_mul_distrib]
  change (F/(A*B))^a*(A*J^s)^a=(F*J/B)^a*J
  rw [←mul_rpow (by positivity) (by positivity)]
  have base : F/(A*B)*(A*J^s)=(F*J/B)*J^(s-1) := by
    rw [show J^s=J^(s-1)*J by rw [←pow_succ]; congr 1; omega]
    field_simp
  have exp : ((s-1:ℕ):ℝ)=(s:ℝ)-1 := by rw [Nat.cast_sub (by omega : 1≤s),Nat.cast_one]
  rw [base,mul_rpow (by positivity) (by positivity)]
  congr 1
  dsimp [a]
  rw [←exp,pow_rpow_inv_natCast jp.le (by omega : s-1≠0)]

variable [Nonempty P]

/-- Corollary 6.8 with each selected incidence count divided by the degree
of that variety. -/
theorem corollary6_8_of_weighted (bound : WeightedBound k m) (large : 1<order m) (mp : ∀i,0<m i)
    (point : P→Point (dimension k m) K) (inj : Function.Injective point)
    (W : L→Variety K (dimension k m)) (color : L→Fin r) (dim : ∀l,(W l).dim=k (color l))
    (marks : P→Finset L) (joint : ∀p,marks p∈edgesAt W color m (point p)) :
    (∑p,(∏l∈marks p,((markedCount marks l:ℝ)/(W l).degree))^(((order m:ℝ)-1)⁻¹))/(Fintype.card P:ℝ) ≤
      ((((dimension k m).factorial:ℝ)*Fintype.card P)/(∏i,((k i).factorial:ℝ)^(m i)))^(((order m:ℝ)-1)⁻¹) := by
  let w (l : L) := (markedCount marks l:ℝ)/(W l).degree
  have h := bound K P L point inj W color dim marks joint w (fun _=>by dsimp [w]; positivity)
  have total (i : Fin r) : (∑l∈univ.filter (fun l=>color l=i), w l*(W l).degree)=(m i:ℝ)*Fintype.card P := by
    have cancel (l) : w l*(W l).degree=(markedCount marks l:ℝ) :=
      div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (W l).positive.ne')
    simp only [cancel]
    exact_mod_cast marked_count_class color marks (fun p=>((mem_edgesAt ..).mp (joint p)).2) i
  simp only [total] at h
  have jp : (0:ℝ)<Fintype.card P := Nat.cast_pos.mpr Fintype.card_pos
  rw [scale k m large mp jp] at h
  exact (div_le_iff₀ jp).mpr h

/-- For degree-one varieties, the original formula for importance applies. -/
theorem corollary6_8_degree_one_of_weighted (bound : WeightedBound k m)
    (large : 1<order m) (mp : ∀i,0<m i)
    (point : P→Point (dimension k m) K) (inj : Function.Injective point)
    (W : L→Variety K (dimension k m)) (color : L→Fin r) (dim : ∀l,(W l).dim=k (color l))
    (degree : ∀l,(W l).degree=1) (marks : P→Finset L) (joint : ∀p,marks p∈edgesAt W color m (point p)) :
    (∑p,(∏l∈marks p,(markedCount marks l:ℝ))^(((order m:ℝ)-1)⁻¹))/(Fintype.card P:ℝ) ≤
      ((((dimension k m).factorial:ℝ)*Fintype.card P)/(∏i,((k i).factorial:ℝ)^(m i)))^(((order m:ℝ)-1)⁻¹) := by
  simpa only [degree,Nat.cast_one,div_one] using
    corollary6_8_of_weighted bound large mp point inj W color dim marks joint

end
end TightJoints.Varieties
