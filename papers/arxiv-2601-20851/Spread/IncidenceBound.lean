import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Jensen's inequality and the two Bernoulli bounds at the end of §4. -/

namespace Spread
open Finset Real
noncomputable section

/-- The multiplicity moment obtained by expanding Lemma 4.4 and using the incidence sum. -/
theorem incidence_moment {ι : Type*} (N : Finset ι) (m : ι → ℝ) {q x a : ℝ}
    (ha : 0<a) (hx : 0≤x) (hm : ∀ i ∈ N, 0≤m i)
    (mass : ∑ i ∈ N, m i=(q-1)*x)
    (bound : ∑ i ∈ N, m i*((m i)^a-1) ≤ x*(x^a-1)) :
    ∑ i ∈ N, (m i)^(1+a) ≤ x^(1+a)+(q-2)*x := by
  have add (v : ℝ) (hv : 0≤v) : v^(1+a)=v*v^a := by
    rw [Real.rpow_add' hv (by linarith : 1+a≠0), Real.rpow_one]
  have eq : ∑ i ∈ N, m i*((m i)^a-1) =
      (∑ i ∈ N, (m i)^(1+a)) - ∑ i ∈ N, m i := by
    rw [←sum_sub_distrib]
    exact sum_congr rfl (fun i hi => by rw [add _ (hm _ hi)]; ring)
  rw [eq,mass] at bound
  rw [add _ hx]
  linarith

/-- Jensen with zero multiplicities on the unused points. -/
theorem incidence_jensen {ι : Type*} (N : Finset ι) (m : ι → ℝ) {q Q x a : ℝ}
    (ha : 0<a) (hx : 0≤x) (hm : ∀ i ∈ N, 0≤m i) (room : (N.card:ℝ)+x≤Q)
    (mass : ∑ i ∈ N, m i=(q-1)*x)
    (bound : ∑ i ∈ N, m i*((m i)^a-1) ≤ x*(x^a-1)) :
    ((q-1)*x)^(1+a) ≤ (Q-x)^a*(x^(1+a)+(q-2)*x) := by
  have h := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg N (f:=m) (by linarith : 1≤1+a) hm
  rw [mass,show 1+a-1=a by ring] at h
  refine h.trans (mul_le_mul ?_ (incidence_moment N m ha hx hm mass bound) ?_ ?_)
  · exact Real.rpow_le_rpow (Nat.cast_nonneg _) (by linarith) ha.le
  · exact sum_nonneg fun i h => Real.rpow_nonneg (hm _ h) _
  · exact Real.rpow_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) N.card]) _

/-- The normalized form of Jensen in the proof, with Q=q^d and a=1/(d−1).
It is written without division by the number of unmarked positions. -/
theorem normalized_incidence {q Q x a : ℝ} (hq : 1<q) (hQ : 0<Q) (hx : 0<x) (space : x≤Q)
    (scale : Q^a=q^(1+a))
    (bound : ((q-1)*x)^(1+a) ≤ (Q-x)^a*(x^(1+a)+(q-2)*x)) :
    (1-1/q)^(1+a) ≤ (1-x/Q)^a*(1+(q-2)/x^a) := by
  have qp : 0<q := by linarith
  have qp1 := Real.rpow_pos_of_pos qp (1+a)
  have xa := Real.rpow_pos_of_pos hx a
  have xpos := Real.rpow_pos_of_pos hx (1+a)
  have left : 1-1/q=(q-1)/q := by field_simp
  have right : 1-x/Q=(Q-x)/Q := by field_simp
  rw [left,right, Real.div_rpow (by linarith) qp.le, Real.div_rpow (by linarith) hQ.le,scale]
  rw [Real.mul_rpow (by linarith) hx.le] at bound
  have e : x^(1+a) = x*x^a := by rw [Real.rpow_add hx,Real.rpow_one]
  rw [e] at bound
  field_simp
  apply le_of_mul_le_mul_left (a:=x) _ hx
  nlinarith only [bound]

/-- Multiplying Bernoulli's bounds avoids a case split between small and large x. -/
theorem incidence_bernoulli {q Q x a : ℝ} (hq : 2≤q) (hQ : 0<Q) (hx : 0<x) (space : x≤Q)
    (ha : 0<a) (ha' : a≤1) (bound : (1-1/q)^(1+a) ≤ (1-x/Q)^a*(1+(q-2)/x^a)) :
    a*x/Q - (1+a)/q ≤ (q-2)/x^a := by
  have qp : 0<q := by linarith
  have h1 := one_add_mul_self_le_rpow_one_add (s:=-(1/q))
    (by have h := (div_le_one qp).mpr (show 1≤q by linarith); linarith) (p:=1+a) (by linarith)
  have h2 := rpow_one_add_le_one_add_mul_self (s:=-(x/Q))
    (by have h := (div_le_one hQ).mpr space; linarith) (p:=a) ha.le ha'
  simp only [←sub_eq_add_neg] at h1 h2
  have y : 0≤(q-2)/x^a := div_nonneg (by linarith) (Real.rpow_nonneg hx.le _)
  have b := h1.trans (bound.trans (mul_le_mul_of_nonneg_right h2 (by linarith)))
  have nn : 0≤a*(x/Q)*((q-2)/x^a) := by positivity
  rw [show (1+a)/q = (1+a)*(1/q) by ring, show a*x/Q=a*(x/Q) by ring]
  nlinarith only [b,nn]

private theorem shifted_rpow_bound {x c M a : ℝ} (hc : 0≤c) (hM : 0≤M) (ha : 0<a)
    (bound : (x-c)*x^a ≤ M) : x ≤ c+M^(1/(1+a)) := by
  by_cases h : x≤c
  · exact h.trans (le_add_of_nonneg_right (Real.rpow_nonneg hM _))
  have pos : 0<x-c := by linarith
  have sm : (x-c)^a ≤ x^a := Real.rpow_le_rpow pos.le (by linarith) ha.le
  have e : (x-c)^(1+a) ≤ M := by
    rw [Real.rpow_add pos,Real.rpow_one]
    exact (mul_le_mul_of_nonneg_left sm pos.le).trans bound
  have last := Real.rpow_le_rpow (Real.rpow_nonneg pos.le _) e (by positivity : 0≤1/(1+a))
  rw [←Real.rpow_mul pos.le,show (1+a)*(1/(1+a))=1 by field_simp,Real.rpow_one] at last
  linarith

/-- A quantitative form of the last displayed estimate. The additive lower-order term
handles the regime where the number of lines is comparable to q^(d−1). -/
theorem incidence_sharp_bound {d q x : ℝ} (hd : 2≤d) (hq : 2≤q) (hx : 0≤x) (space : x≤q^d)
    (jensen : ((q-1)*x)^(1+1/(d-1)) ≤ (q^d-x)^(1/(d-1))*(x^(1+1/(d-1))+(q-2)*x)) :
    x ≤ d*q^(d-1) + (d-1)^((d-1)/d)*q^(d-1)*(q-2)^((d-1)/d) := by
  have dp : 0<d := by linarith
  have dm : 0<d-1 := by linarith
  have qp : 0<q := by linarith
  have q2 : 0≤q-2 := by linarith
  let a := 1/(d-1)
  let Q := q^d
  have ha : 0<a := by dsimp [a]; positivity
  have ha1 : a≤1 := (div_le_one dm).mpr (by linarith)
  have qQ : 0<Q := Real.rpow_pos_of_pos qp _
  have scale : Q^a=q^(1+a) := by
    rw [show Q=q^d from rfl, ←Real.rpow_mul qp.le]
    congr 1
    dsimp [a]
    field_simp
    ring
  by_cases xp : 0<x
  · have norm := normalized_incidence (by linarith : 1<q) qQ xp space scale jensen
    have bern := incidence_bernoulli hq qQ xp space ha ha1 norm
    have xa := Real.rpow_pos_of_pos xp a
    have Qfactor : q^(d-1)*q=Q := by
      rw [←Real.rpow_add_one qp.ne',sub_add_cancel]
    have da : (d-1)*a=1 := by dsimp [a]; field_simp
    have dd : (d-1)*(1+a)=d := by linarith only [da]
    have combined : (x-d*q^(d-1))*x^a ≤ (d-1)*Q*(q-2) := by
      have l := (le_div_iff₀ xa).mp bern
      have eq : (a*x/Q-(1+a)/q)*((d-1)*Q)=x-d*q^(d-1) := by
        rw [sub_mul]
        have e : a*x/Q*((d-1)*Q)=x := by field_simp; nlinarith [da]
        have f : (1+a)/q*((d-1)*Q)=d*q^(d-1) := by
          field_simp
          nlinarith only [congrArg (·*Q) dd,congrArg (d*·) Qfactor]
        rw [e,f]
      rw [←eq]
      calc
        _ = (a*x/Q-(1+a)/q)*x^a*((d-1)*Q) := by ring
        _ ≤ (q-2)*((d-1)*Q) := mul_le_mul_of_nonneg_right l (mul_nonneg dm.le qQ.le)
        _ = _ := by ring
    have sh := shifted_rpow_bound (mul_nonneg dp.le (Real.rpow_nonneg qp.le _))
      (mul_nonneg (mul_nonneg dm.le qQ.le) q2) ha combined
    have ex : 1/(1+a)=(d-1)/d := by dsimp [a]; field_simp; ring
    rw [ex,Real.mul_rpow (mul_nonneg dm.le qQ.le) q2,
      Real.mul_rpow dm.le qQ.le,show Q=q^d from rfl,←Real.rpow_mul qp.le,
      show d*((d-1)/d)=d-1 by field_simp] at sh
    exact sh
  · have z : x=0 := by linarith
    rw [z]
    positivity

theorem incidence_uniform_bound {d q x : ℝ} (hd : 2≤d) (hq : 2≤q)
    (sharp : x ≤ d*q^(d-1) + (d-1)^((d-1)/d)*q^(d-1)*(q-2)^((d-1)/d)) :
    x ≤ 2*d*q^(d-1/d) := by
  have dp : 0<d := by linarith
  have qp : 0<q := by linarith
  let b := (d-1)/d
  have bp : 0≤b := div_nonneg (by linarith) dp.le
  have b1 : b≤1 := (div_le_one dp).mpr (by linarith)
  have db : (d-1)^b ≤ d := by
    have h := Real.rpow_le_rpow_of_exponent_le (by linarith : 1≤d-1) b1
    rw [Real.rpow_one] at h
    linarith
  have qb := Real.rpow_le_rpow (by linarith : 0≤q-2) (by linarith : q-2≤q) bp
  have sum : d-1+b=d-1/d := by dsimp [b]; field_simp; ring
  have pow : q^(d-1)*q^b=q^(d-1/d) := by rw [←Real.rpow_add qp,sum]
  have e : q^(d-1) ≤ q^(d-1/d) := by
    rw [←sum]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have l := mul_le_mul_of_nonneg_left e dp.le
  have r : (d-1)^b*q^(d-1)*(q-2)^b ≤ d*q^(d-1/d) := by
    rw [←pow,←mul_assoc]
    exact mul_le_mul (mul_le_mul_of_nonneg_right db (Real.rpow_nonneg qp.le _)) qb
      (Real.rpow_nonneg (by linarith) _) (mul_nonneg dp.le (Real.rpow_nonneg qp.le _))
  exact sharp.trans ((add_le_add l r).trans_eq (by ring))

theorem spread_incidence_sharp {ι : Type*} (N : Finset ι) (m : ι → ℕ) {d q x : ℕ}
    (hd : 2≤d) (hq : 2≤q) (room : N.card+x≤q^d) (mass : ∑ i ∈ N, m i=(q-1)*x)
    (bound : ∑ i ∈ N, (m i:ℝ)*((m i:ℝ)^(1/((d:ℝ)-1))-1) ≤ (x:ℝ)*((x:ℝ)^(1/((d:ℝ)-1))-1)) :
    (x:ℝ) ≤ (d:ℝ)*(q:ℝ)^((d:ℝ)-1) +
      ((d:ℝ)-1)^(((d:ℝ)-1)/d)*(q:ℝ)^((d:ℝ)-1)*((q:ℝ)-2)^(((d:ℝ)-1)/d) := by
  have dr : 2≤(d:ℝ) := by exact_mod_cast hd
  have qr : 2≤(q:ℝ) := by exact_mod_cast hq
  have room' : (N.card:ℝ)+(x:ℝ) ≤ (q:ℝ)^d := by exact_mod_cast room
  have mass' : ∑ i ∈ N, (m i:ℝ) = ((q:ℝ)-1)*(x:ℝ) := by
    have e : ∑ i ∈ N, (m i:ℝ) = ((q-1:ℕ):ℝ)*(x:ℝ) := by exact_mod_cast mass
    simpa only [Nat.cast_sub (by omega : 1≤q),Nat.cast_one] using e
  rw [←Real.rpow_natCast] at room'
  refine incidence_sharp_bound dr qr (Nat.cast_nonneg _) (by linarith [Nat.cast_nonneg (α:=ℝ) N.card]) ?_
  exact incidence_jensen N (fun i => (m i:ℝ)) (by exact div_pos zero_lt_one (by linarith))
    (Nat.cast_nonneg _) (fun _ _ => Nat.cast_nonneg _) room' mass' bound

/-- The dimension-only uniform consequence of Lemma 4.4, for every q≥2 including empty L. -/
theorem spread_incidence_bound {ι : Type*} (N : Finset ι) (m : ι → ℕ) {d q x : ℕ}
    (hd : 2≤d) (hq : 2≤q) (room : N.card+x≤q^d) (mass : ∑ i ∈ N, m i=(q-1)*x)
    (bound : ∑ i ∈ N, (m i:ℝ)*((m i:ℝ)^(1/((d:ℝ)-1))-1) ≤ (x:ℝ)*((x:ℝ)^(1/((d:ℝ)-1))-1)) :
    (x:ℝ) ≤ 2*(d:ℝ)*(q:ℝ)^((d:ℝ)-1/(d:ℝ)) :=
  incidence_uniform_bound (by exact_mod_cast hd) (by exact_mod_cast hq)
    (spread_incidence_sharp N m hd hq room mass bound)

/-- The leading constant in the final display, stated with its uniform quantifiers.
The threshold depends only on d and ε. -/
theorem incidence_asymptotic {d : ℕ} (hd : 2≤d) {ε : ℝ} (he : 0<ε) :
    ∃ q₀ : ℕ, ∀ q ≥ q₀, ∀ {ι : Type*} (N : Finset ι) (m : ι → ℕ) (x : ℕ),
      N.card+x≤q^d → (∑ i ∈ N, m i=(q-1)*x) →
      (∑ i ∈ N, (m i:ℝ)*((m i:ℝ)^(1/((d:ℝ)-1))-1) ≤ (x:ℝ)*((x:ℝ)^(1/((d:ℝ)-1))-1)) →
      (x:ℝ) ≤ (1+ε)*((d:ℝ)-1)^(((d:ℝ)-1)/d)*(q:ℝ)^((d:ℝ)-1)*((q:ℝ)-2)^(((d:ℝ)-1)/d) := by
  have dr : (2:ℝ)≤d := by exact_mod_cast hd
  let b := ((d:ℝ)-1)/d
  let c := ((d:ℝ)-1)^b
  have bp : 0<b := div_pos (by linarith) (by linarith)
  have cp : 0<c := Real.rpow_pos_of_pos (by linarith) _
  have growing : Filter.Tendsto (fun q : ℕ => ((q:ℝ)-2)^b) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop bp).comp ((Filter.tendsto_atTop_add_const_right _ (-2)
        (tendsto_natCast_atTop_atTop (R:=ℝ))).congr (fun _ => by simp [sub_eq_add_neg]))
  obtain ⟨K,hK⟩ := Filter.tendsto_atTop_atTop.mp growing ((d:ℝ)/(ε*c))
  refine ⟨max 2 K,fun q hq ι N m x room mass bound => ?_⟩
  have high := hK q (le_of_max_le_right hq)
  have budget := (div_le_iff₀ (mul_pos he cp)).mp high
  have main := spread_incidence_sharp N m hd (le_of_max_le_left hq) room mass bound
  have err := mul_le_mul_of_nonneg_right budget (Real.rpow_nonneg (Nat.cast_nonneg q) ((d:ℝ)-1))
  change (x:ℝ) ≤ (1+ε)*c*(q:ℝ)^((d:ℝ)-1)*((q:ℝ)-2)^b
  change (x:ℝ) ≤ (d:ℝ)*(q:ℝ)^((d:ℝ)-1)+c*(q:ℝ)^((d:ℝ)-1)*((q:ℝ)-2)^b at main
  nlinarith only [main,err]

end
end Spread
