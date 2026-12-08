import GraphPolyNormal.MonicCriterion

namespace GraphPolyNormal
open Polynomial Finset Asymptotics Filter
noncomputable section

private theorem one_reverse : (1:ℝ[X]).reverse=1 := by simpa only [C_1] using reverse_C (1:ℝ)

private theorem x_reverse : (X:ℝ[X]).reverse=1 := by simpa only [one_mul,one_reverse] using reverse_mul_X (1:ℝ[X])

theorem reverse_of_prod {ι : Type*} (S : Finset ι) (g : ι→ℝ[X]) :
    (∏i∈S,g i).reverse=∏i∈S,(g i).reverse := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [one_reverse]
  | insert a S ha ih => simp only [prod_insert ha,reverse_mul_of_domain,ih]

theorem reverse_linear (r : ℝ) (ne : r≠0) : (X+C r).reverse=C r*(X+C r⁻¹) := by
  simp only [reverse_add_C,natDegree_X,pow_one,mul_add,←C_mul,mul_inv_cancel₀ ne,C_1]
  have x := reverse_mul_X (1:ℝ[X])
  simpa only [one_mul,one_reverse] using congrArg (fun p:ℝ[X]=>p+C r*X) x |>.trans (add_comm ..)

theorem reverse_splits {P : ℝ[X]} (h : P.Splits) : P.reverse.Splits := by
  rw [congrArg Polynomial.reverse (real_factorization h),reverse_mul_of_domain,reverse_C,reverse_of_prod]
  apply (Splits.C _).mul
  apply Splits.prod
  intro i _
  by_cases z : rootRow P i=0
  · simp [z,x_reverse]
  · rw [reverse_linear _ z]
    exact (Splits.C _).mul (Splits.X_add_C _)

theorem reverse_root (P : ℝ[X]) {x : ℝ} (h : x≠0) : P.reverse.IsRoot x⁻¹ ↔ P.IsRoot x := by
  letI := invertibleOfNonzero h
  simpa only [IsRoot,eval,invOf_eq_inv] using eval₂_reverse_eq_zero_iff (RingHom.id ℝ) x P

theorem unit_reverse {P : ℝ[X]} (unit : P.coeff 0=1) :
    P.reverse.Monic ∧ P.reverse.natDegree=P.natDegree ∧ P.reverse.reverse=P := by
  have tr : P.natTrailingDegree=0 := Nat.eq_zero_of_le_zero (natTrailingDegree_le_of_ne_zero (unit ▸ one_ne_zero))
  have deg : P.reverse.natDegree=P.natDegree := by rw [reverse_natDegree,tr,Nat.sub_zero]
  refine ⟨?_,deg,?_⟩
  · change P.reverse.leadingCoeff=1
    rwa [reverse_leadingCoeff,trailingCoeff,tr]
  · change (P.reflect P.natDegree).reflect P.reverse.natDegree=P
    rw [deg,reflect_reflect]

theorem reverse_recovers_row {P : ℝ[X]} (unit : P.coeff 0=1) (split : P.Splits)
    (natural : ∀k,∃a:ℕ,P.coeff k=a) :
    let r := rootRow P.reverse
    (∀i,0<r i) ∧ P=C (∏i,r i)*∏i,(X+C (r i)⁻¹) := by
  intro r
  obtain ⟨mon,_,inv⟩ := unit_reverse unit
  have fac := monic_factorization mon (reverse_splits split)
  have nonzero : P≠0 := fun z=>by simp [z] at unit
  have c0 : P.reverse.coeff 0≠0 := (coeff_zero_reverse _).trans_ne (leadingCoeff_ne_zero.mpr nonzero)
  have pos (i) : 0<r i := by
    apply lt_of_le_of_ne
    · apply nonneg_rootRow mon.ne_zero
      intro k
      obtain ⟨a,h⟩ := natural (revAt P.natDegree k)
      rw [coeff_reverse,h]
      positivity
    · intro h
      have zero : r i=0 := h.symm
      have coeff := congrArg (fun Q:ℝ[X]=>Q.coeff 0) fac
      simp only [coeff_zero_prod,coeff_add,coeff_X_zero,coeff_C_zero,zero_add] at coeff
      exact c0 (coeff.trans (prod_eq_zero (mem_univ i) zero))
  refine ⟨pos,?_⟩
  have rev := congrArg Polynomial.reverse fac
  rw [inv,reverse_of_prod] at rev
  calc
    _ = _ := rev
    _ = ∏i,(C (r i)*(X+C (r i)⁻¹)) := prod_congr rfl (fun i _=>reverse_linear _ (pos i).ne')
    _ = _ := by rw [prod_mul_distrib,map_prod]

theorem reverse_variance (P : ℕ→ℝ[X]) (unit : ∀n,(P n).coeff 0=1) (split : ∀n,(P n).Splits)
    (natural : ∀n k,∃a:ℕ,(P n).coeff k=a) (degree : Tendsto (fun n=>(P n).natDegree) atTop atTop)
    (small : (fun n=>(P n).coeff 1) =o[atTop] (fun n=>((P n).natDegree:ℝ)^2)) :
    Tendsto (fun n=>∑i,rootRow (P n).reverse i/(1+rootRow (P n).reverse i)^2) atTop atTop := by
  let Q n := (P n).reverse
  have eq (n) : nonzeroCount (Q n)=(P n).natDegree := by
    have ne : P n≠0 := fun z=>by have := unit n; simp [z] at this
    have z : ¬(Q n).IsRoot 0 := by simpa [Q,IsRoot,←coeff_zero_eq_eval_zero] using leadingCoeff_ne_zero.mpr ne
    simp only [nonzeroCount,rootMultiplicity_eq_zero z,Nat.sub_zero,Q,(unit_reverse (unit n)).2.1]
  have next (n) : (Q n).nextCoeff=(P n).coeff 1 := by
    rw [←coeff_one_reverse,(unit_reverse (unit n)).2.2]
  apply monic_variance Q (fun n=>(unit_reverse (unit n)).1) (fun n=>reverse_splits (split n))
    (fun n k=>by rw [show Q n=(P n).reverse by rfl,coeff_reverse]; exact natural n _)
  · filter_upwards [degree.eventually_ge_atTop 1] with n hn
    rw [eq]
    omega
  · simpa only [next,eq] using small

end
end GraphPolyNormal
