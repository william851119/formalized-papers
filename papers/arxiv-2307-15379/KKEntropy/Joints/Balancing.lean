import KKEntropy.Joints.BalancingPotential
import KKEntropy.Joints.BalancingCuts
import Mathlib.Analysis.Calculus.LocalExtr.Basic

namespace KKEntropy.Joints
open Finset Real
open scoped Classical
noncomputable section
variable {P L : Type*} [Fintype P] [Fintype L] [Nonempty P]

namespace Balance

/-- At a minimum, varying one logarithmic weight gives the balancing equation
at its point. The exponential coordinates give strictly positive weights. -/
theorem exists_weights (N : L→Finset P) (live : ∀l,(N l).Nonempty)
    (w : L→ℝ) (wpos : ∀l,0≤w l) (m : ℝ) (total : (∑ l,w l)=m*(Fintype.card P))
    (cuts : ∀ S : Finset P,S.Nonempty → S≠univ → m*S.card<∑l∈touched N S,w l) :
    ∃ z : P→ℝ, (∀p,0<z p) ∧ ∀p,
      (∑ l∈univ.filter (fun l => p∈N l), w l*z p/(∑ q∈N l,z q))=m := by
  classical
  obtain ⟨x,least⟩ := exists_min N live w wpos m total cuts
  refine ⟨fun q => exp (x q),fun _ => exp_pos _,fun p => ?_⟩
  let a (r : ℝ) (q : P) := if q=p then x q+r else x q
  have base : a 0=x := by funext q; simp [a]
  have hd (q : P) : HasDerivAt (fun r => a r q) (if q=p then 1 else 0) 0 := by
    by_cases h : q=p
    · simpa [a,h] using (hasDerivAt_id (0:ℝ)).const_add (x q)
    · simpa [a,h] using hasDerivAt_const (0:ℝ) (x q)
  have ed (q : P) : HasDerivAt (fun r => exp (a r q)) (if q=p then exp (x q) else 0) 0 := by
    by_cases h : q=p <;> simpa [base,h] using (hd q).exp
  have md (l : L) : HasDerivAt (fun r => mass N (a r) l) (if p∈N l then exp (x p) else 0) 0 := by
    simpa [mass] using HasDerivAt.fun_sum (u := N l) (fun q _ => ed q)
  have ld (l : L) : HasDerivAt (fun r => w l*log (mass N (a r) l))
      (if p∈N l then w l*exp (x p)/mass N x l else 0) 0 := by
    have h := ((md l).log (by rw [base]; exact (mass_pos N live x l).ne')).const_mul (w l)
    by_cases hp : p∈N l <;> simpa [hp,base,mul_div_assoc] using h
  have sd : HasDerivAt (fun r => ∑q,a r q) 1 0 := by
    simpa using HasDerivAt.fun_sum (u := univ) (fun q _ => hd q)
  have calcD := (HasDerivAt.fun_sum (u := univ) (fun l _ => ld l)).sub (sd.const_mul m)
  have localMin : IsLocalMin (fun r => potential N w m (a r)) 0 :=
    (isMinOn_univ_iff.mpr (fun r => by rw [base]; exact least (a r))).isLocalMin Filter.univ_mem
  have eq := localMin.deriv_eq_zero
  rw [(show HasDerivAt (fun r => potential N w m (a r)) _ 0 from calcD).deriv] at eq
  simpa [sum_filter,←sub_eq_zero,mass] using eq

end Balance

namespace Configuration
variable {F : Type*} [Field F] {d : ℕ} (C : Configuration F P L d)

/-- Positive balanced weights for a critical configuration (Lemma 3.11 of the
companion paper). Incidences are the lines marked at each joint. -/
theorem exists_balanced (crit : C.Critical) (used : C.linesOn univ=univ) :
    ∃ z : P→ℝ, (∀p,0<z p) ∧ ∀p,
      (∑ i : Fin d, (C.lineWeight (C.pick p i):ℝ)*z p /
        (∑ q∈C.linePoints (C.pick p i), z q)) = (d:ℝ)-(Fintype.card L:ℝ)/Fintype.card P := by
  classical
  have live (l : L) := (C.linePoints_nonempty_iff l).mpr (used ▸ mem_univ l)
  obtain ⟨z,pos,rows⟩ := Balance.exists_weights C.linePoints live (fun l => (C.lineWeight l:ℝ))
    (fun _ => Nat.cast_nonneg _) _ (C.balancing_total used) (C.balancing_cuts crit used)
  refine ⟨z,pos,fun p => ?_⟩
  have setEq : univ.filter (fun l => p∈C.linePoints l)=C.star p := by ext l; simp
  have row := rows p
  rw [setEq,star,sum_image (fun i _ j _ h => C.pick_injective p h)] at row
  exact row

/-- The parameters of the priority polytopes associated to the joint weights. -/
def beta (z : P→ℝ) (p : P) (i : Fin d) : ℝ :=
  1-(C.lineWeight (C.pick p i):ℝ)*z p/(∑q∈C.linePoints (C.pick p i),z q)

/-- With balanced weights every joint has mean parameter `L/(dJ)`, the form
used in the polytope volume bound. -/
theorem exists_balanced_beta (crit : C.Critical) (used : C.linesOn univ=univ) :
    ∃ z : P→ℝ, (∀p,0<z p) ∧ ∀p,
      (∑ i,C.beta z p i)/d = (Fintype.card L:ℝ)/((d:ℝ)*Fintype.card P) := by
  obtain ⟨z,hz,rows⟩ := C.exists_balanced crit used
  refine ⟨z,hz,fun p => ?_⟩
  simp only [beta,sum_sub_distrib,rows p,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,mul_one,sub_sub_cancel,div_div,mul_comm (Fintype.card P:ℝ)]

end Configuration
end
end KKEntropy.Joints
