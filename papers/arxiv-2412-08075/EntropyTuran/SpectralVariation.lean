import EntropyTuran.SpectralOrdering
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

namespace EntropyTuran.Spectral
open CliquePowers CliquePowers.Entropy Finset Real Filter
open scoped Classical Topology
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {A : Finset (Finset V)} {k : ℕ}

def incidenceMean (k : ℕ) (q : ↥A→ℝ) (v : V) := (∑e : ↥A,if v∈e.val then q e else 0)/(k:ℝ)
def variableScore (k : ℕ) (p : ℝ) (q : ↥A→ℝ) :=
  (∑e, term (q e)) - (k:ℝ)/p * ∑v,term (incidenceMean k q v)

theorem score_orderLaw (h : Uniform A k) (p : ℝ) (q : Law ↥A) (i : Fin k) :
    logScore p i (orderLaw h q)=log (k.factorial:ℝ)+variableScore k p q.mass := by
  have nz : (k:ℝ)≠0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Fin.pos i))
  have mm (v) : (marginal i (orderLaw h q)).mass v=incidenceMean k q.mass v :=
    (eq_div_iff nz).mpr (by rw [mul_comm]; exact marginal_orderLaw h q i v)
  rw [logScore,orderLaw_entropy]
  simp only [variableScore,nats,mm]
  ring

private def delta {E : Type*} [DecidableEq E] (a b e : E) : ℝ :=
  (if e=a then 1 else 0) - (if e=b then 1 else 0)

omit [Fintype V] in
private theorem mean_delta (a b : ↥A) (v : V) :
    incidenceMean k (delta a b) v =
      ((if v∈a.val then 1 else 0)-(if v∈b.val then 1 else 0))/(k:ℝ) := by
  unfold incidenceMean delta
  congr 1
  have pick (e c : ↥A) : (if v∈e.val then (if e=c then (1:ℝ) else 0) else 0)=
      if e=c then (if v∈c.val then 1 else 0) else 0 := by by_cases eq : e=c <;> simp [eq]
  have row (e : ↥A) : (if v∈e.val then ((if e=a then (1:ℝ) else 0)-(if e=b then 1 else 0)) else 0)=
      (if e=a then (if v∈a.val then 1 else 0) else 0)-(if e=b then (if v∈b.val then 1 else 0) else 0) := by
    rw [←pick e a,←pick e b]; by_cases yes : v∈e.val <;> simp [yes]
  simp only [row,sum_sub_distrib,sum_ite_eq',mem_univ,if_true]

omit [Fintype V] in
private theorem mean_shift (q b : ↥A→ℝ) (t : ℝ) (v : V) :
    incidenceMean k (fun e => q e+t*b e) v = incidenceMean k q v+t*incidenceMean k b v := by
  unfold incidenceMean
  have row (e : ↥A) : (if v∈e.val then q e+t*b e else 0)=
      (if v∈e.val then q e else 0)+t*(if v∈e.val then b e else 0) := by by_cases yes : v∈e.val <;> simp [yes]
  simp only [row,sum_add_distrib,←mul_sum]
  ring

private theorem term_affine (a b : ℝ) (nz : b≠0→0<a) :
    HasDerivAt (fun t => term (a+t*b)) (-(log a+1)*b) 0 := by
  by_cases zero : b=0
  · simpa [zero] using (hasDerivAt_const (0:ℝ) (term a))
  · have f := (hasDerivAt_id (0:ℝ)).mul_const b |>.const_add a
    have ne : a+0*b≠0 := by simpa using (nz zero).ne'
    have der := (f.mul (f.log ne)).neg
    convert der using 1 <;> first | rfl | (dsimp; field_simp [(nz zero).ne']; ring)

/-- The first-order Lagrange condition in Proposition 5.4 along the transfer
which adds probability to one positive edge and subtracts it from another. -/
private theorem lagrange_transfer (p : ℝ) (i : Fin k) (q : Law ↥A)
    (maximal : ∀q' : Law ↥A,variableScore k p q'.mass≤variableScore k p q.mass)
    (a b : ↥A) (aPos : 0<q.mass a) (bPos : 0<q.mass b) :
    (∑e : ↥A, -(log (q.mass e)+1)*delta a b e) -
      (k:ℝ)/p * ∑v, -(log (incidenceMean k q.mass v)+1)*incidenceMean k (delta a b) v = 0 := by
  let f (t : ℝ) (e : ↥A) := q.mass e+t*delta a b e
  have touched (e : ↥A) (ne : delta a b e ≠ 0) : 0<q.mass e := by
    by_cases ea : e=a
    · exact ea ▸ aPos
    by_cases eb : e=b
    · exact eb ▸ bPos
    simp [delta,ea,eb] at ne
  have incidencePos (v : V) (ne : incidenceMean k (delta a b) v ≠ 0) : 0 < incidenceMean k q.mass v := by
    have bound (e : ↥A) (he : v∈e.val) (hpos : 0<q.mass e) : 0 < incidenceMean k q.mass v := by
      apply div_pos _ (Nat.cast_pos.mpr (Fin.pos i))
      exact hpos.trans_le (by simpa only [if_pos he] using
        (single_le_sum (s:=univ) (f:=fun t : ↥A => if v∈t.val then q.mass t else 0)
          (fun t _ => by split <;> first | exact q.nonneg _ | exact le_rfl) (mem_univ e)))
    by_cases va : v∈a.val
    · exact bound a va aPos
    by_cases vb : v∈b.val
    · exact bound b vb bPos
    simp [mean_delta,va,vb] at ne
  have allNN : ∀ᶠ t in 𝓝 (0:ℝ), ∀e,0≤f t e := by
    apply Filter.eventually_all.mpr
    intro e
    by_cases z : delta a b e=0
    · exact Eventually.of_forall (fun _ => by simpa [f,z] using q.nonneg e)
    have pos : 0<f 0 e := by simpa [f] using touched e z
    have cont : Continuous (fun t => f t e) := continuous_const.add (continuous_id.mul_const _)
    exact (cont.continuousAt.eventually (lt_mem_nhds pos)).mono (fun _ h=>h.le)
  have sums (t : ℝ) : ∑e,f t e=1 := by
    simp [f,delta,sum_add_distrib,←mul_sum,sum_sub_distrib]
    exact q.total
  have localMax : IsLocalMax (fun t=>variableScore k p (f t)) 0 := by
    filter_upwards [allNN] with t ht
    simpa [f] using maximal (⟨f t,ht,sums t⟩ : Law ↥A)
  apply localMax.hasDerivAt_eq_zero
  apply HasDerivAt.sub
  · exact HasDerivAt.fun_sum fun e _ => term_affine _ _ (touched e)
  · apply HasDerivAt.const_mul
    have eq (t : ℝ) : (∑v,term (incidenceMean k (f t) v)) =
        ∑v,term (incidenceMean k q.mass v+t*incidenceMean k (delta a b) v) :=
      sum_congr rfl (fun v _=>congrArg term (mean_shift _ _ t v))
    simp_rw [eq]
    exact HasDerivAt.fun_sum fun v _ => term_affine _ _ (incidencePos v)

/-- The Lagrange multiplier is the same on all positive-probability edges.
Exponentiating this formula makes q_e divided by the product of the vertex
weights constant on the support. -/
theorem lagrange_log_ratio (h : Uniform A k) {p : ℝ} (i : Fin k) (q : Law ↥A)
    (maximal : ∀q' : Law ↥A,variableScore k p q'.mass≤variableScore k p q.mass)
    (a b : ↥A) (aPos : 0<q.mass a) (bPos : 0<q.mass b) :
    log (q.mass a)-p⁻¹*∑v∈a.val,log (incidenceMean k q.mass v) =
      log (q.mass b)-p⁻¹*∑v∈b.val,log (incidenceMean k q.mass v) := by
  let g (v : V) := log (incidenceMean k q.mass v)+1
  have point (v : V) : -(log (incidenceMean k q.mass v)+1)*incidenceMean k (delta a b) v =
      ((if v∈b.val then g v else 0) - (if v∈a.val then g v else 0))/(k:ℝ) := by
    rw [mean_delta]; by_cases va : v∈a.val <;> by_cases vb : v∈b.val <;> simp [va,vb,g] <;> ring
  have weightSum (f : V→ℝ) : (∑v,f v/(k:ℝ))=(∑v,f v)/(k:ℝ) := by simp only [div_eq_mul_inv,sum_mul]
  have cg (s : ↥A) : ∑v∈s.val,g v = (∑v∈s.val,log (incidenceMean k q.mass v))+(k:ℝ) := by
    simp only [g,sum_add_distrib,sum_const,nsmul_one,h _ s.property]
  have left : (∑ e : ↥A, -(log (q.mass e)+1)*delta a b e) = log (q.mass b)-log (q.mass a) := by
    simp only [delta,mul_sub,mul_ite,mul_one,mul_zero,sum_sub_distrib,sum_ite_eq',mem_univ,if_true]; ring
  have eq := lagrange_transfer p i q maximal a b aPos bPos
  rw [left] at eq
  simp only [point,weightSum,sum_sub_distrib,sum_ite_mem,univ_inter,cg] at eq
  have kp : (k:ℝ)≠0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Fin.pos i))
  have cancel (x : ℝ) : (k:ℝ)/p*(x/k)=p⁻¹*x := calc
    _ = ((k:ℝ)*(k:ℝ)⁻¹)*(p⁻¹*x) := by ring
    _ = _ := by rw [mul_inv_cancel₀ kp,one_mul]
  rw [cancel] at eq
  linarith

end
end EntropyTuran.Spectral
