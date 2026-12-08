import ColorfulKK.RelativeEntropy
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

namespace ColorfulKK
open Finset Real CliquePowers.Entropy Set
open scoped Classical
noncomputable section

/-- The derivative with respect to the second Bernoulli parameter has magnitude
at least four times the gap, since x(1-x)≤1/4. -/
private theorem binary_pinsker {p q : ℝ} (q0 : 0<q) (qp : q≤p) (p1 : p≤1) :
    2*(p-q)^2 ≤ klTerm p q+klTerm (1-p) (1-q) := by
  let f (x : ℝ) := klTerm p x+klTerm (1-p) (1-x)-2*(p-x)^2
  have cont : ContinuousOn f (Icc q p) := by
    have h : ContinuousOn log (Icc q p) := continuousOn_log.mono (fun x hx=>ne_of_gt (q0.trans_le hx.1))
    by_cases edge : p=1
    · subst p; dsimp [f,klTerm]; simp only [sub_self,zero_mul,add_zero]
      fun_prop
    · have right : ContinuousOn (fun x=>log (1-x)) (Icc q p) := by
        apply ContinuousOn.log (by fun_prop)
        exact fun x hx=>(sub_pos.mpr (hx.2.trans_lt (lt_of_le_of_ne p1 edge))).ne'
      dsimp [f,klTerm]; fun_prop
  have derivation (x : ℝ) (hx : x∈Ioo q p) :
      HasDerivAt f (-(p/x)+(1-p)/(1-x)+4*(p-x)) x := by
    have x0 := q0.trans hx.1
    have x1 := hx.2.trans_le p1
    have l := hasDerivAt_log x0.ne'
    have r := ((hasDerivAt_id x).const_sub 1).log (sub_pos.mpr x1).ne'
    have a := (l.const_sub (log p)).const_mul p
    have b := (r.const_sub (log (1-p))).const_mul (1-p)
    have c := (((hasDerivAt_id x).const_sub p).pow 2).const_mul 2
    convert (a.add b).sub c using 1 <;> first | rfl | (simp only [id_eq]; ring)
  have nonpos (x : ℝ) (hx : x∈Ioo q p) : deriv f x≤0 := by
    rw [(derivation x hx).deriv]
    have x0 := q0.trans hx.1
    have x1 := hx.2.trans_le p1
    have bound : 4*x*(1-x)≤1 := by nlinarith [sq_nonneg (2*x-1)]
    field_simp [x0,(sub_pos.mpr x1)]
    nlinarith [mul_le_mul_of_nonneg_right bound (sub_nonneg.mpr hx.2.le)]
  have anti := antitoneOn_of_deriv_nonpos (convex_Icc q p) cont
    (fun x hx=>(derivation x (by simpa only [interior_Icc] using hx)).differentiableAt.differentiableWithinAt)
    (fun x hx=>nonpos x (by simpa only [interior_Icc] using hx))
  have le := anti (left_mem_Icc.mpr qp) (right_mem_Icc.mpr qp) qp
  change f p≤f q at le
  dsimp only [f] at le
  simp only [klTerm,sub_self,mul_zero,zero_pow (by decide : 2≠0),add_zero] at le
  unfold klTerm; linarith

/-- Sharp Pinsker inequality in natural units, on a finite alphabet. -/
theorem pinsker_nats {α : Type*} [Fintype α] (P Q : Law α) (ac : absContinuous P Q) :
    2*(tv P Q)^2≤klNats P Q := by
  obtain ⟨S,hit⟩ := (tv_event_max P Q).2
  let p := eventMass P S
  let q := eventMass Q S
  have cp (R : Law α) : eventMass R Sᶜ=1-eventMass R S := by
    have h := sum_add_sum_compl S R.mass
    rw [R.total] at h
    unfold eventMass; linarith
  have total := add_le_add (restricted_kl P Q ac S) (restricted_kl P Q ac Sᶜ)
  rw [sum_add_sum_compl,cp,cp] at total
  change klTerm p q+klTerm (1-p) (1-q)≤klNats P Q at total
  have gap : p-q=tv P Q := hit
  have qp : q≤p := by linarith [tv_nonneg P Q]
  have p1 : p≤1 := (sum_le_univ_sum_of_nonneg (fun x=>P.nonneg x)).trans_eq P.total
  have q0 : 0≤q := sum_nonneg (fun x _=>Q.nonneg x)
  rw [←gap]
  refine le_trans ?_ total
  rcases q0.eq_or_lt with z|pos
  · have pz : p=0 := sum_eq_zero (fun x hx=>by
      have small := single_le_sum (fun x _=>Q.nonneg x) hx
      change Q.mass x≤q at small
      apply le_antisymm _ (P.nonneg x)
      exact le_of_not_gt (fun pos=>(ac x pos).not_ge (small.trans_eq z.symm)))
    simp [pz,←z,klTerm]
  · exact binary_pinsker pos qp p1

theorem proposition6_8 {α : Type*} [Fintype α] (P Q : Law α) (ac : absContinuous P Q) :
    tv P Q≤sqrt (log 2/2*klBits P Q) := by
  have log2 : 0<log 2 := log_pos (by norm_num)
  have eq : log 2/2*klBits P Q=klNats P Q/2 := by unfold klBits; field_simp
  rw [eq]
  exact le_sqrt_of_sq_le (by linarith [pinsker_nats P Q ac])

end
end ColorfulKK
