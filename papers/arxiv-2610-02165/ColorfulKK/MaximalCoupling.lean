import ColorfulKK.Variation
import Mathlib.Algebra.BigOperators.Field

namespace ColorfulKK
open Finset CliquePowers.Entropy
open scoped Classical
noncomputable section
variable {X : Type*} [Fintype X]

def Couples (J : Law (X×X)) (P Q : Law X) := push J Prod.fst=P ∧ push J Prod.snd=Q
def mismatch (J : Law (X×X)) := eventMass J (univ.filter fun z=>z.1≠z.2)
def diagonal (P Q : Law X) (x : X) := min (P.mass x) (Q.mass x)

theorem snd_mass {Y : Type*} [Fintype Y] (J : Law (X×Y)) (y : Y) :
    (push J Prod.snd).mass y=∑x,J.mass (x,y) := by simp [push_mass,Fintype.sum_prod_type]

theorem overlap_eq (P Q : Law X) : ∑x,diagonal P Q x=1-tv P Q := by
  have eq (x : X) : 2*diagonal P Q x=P.mass x+Q.mass x-|P.mass x-Q.mass x| := by
    rcases le_total (P.mass x) (Q.mass x) with h|h
    · rw [abs_of_nonpos (sub_nonpos.mpr h),diagonal,min_eq_left h]; ring
    · rw [abs_of_nonneg (sub_nonneg.mpr h),diagonal,min_eq_right h]; ring
  have sum := sum_congr (s₁:=univ) rfl (fun x _=>eq x)
  rw [←mul_sum,sum_sub_distrib,sum_add_distrib,P.total,Q.total] at sum
  unfold tv; linarith

theorem mismatch_eq (J : Law (X×X)) : mismatch J=1-∑x,J.mass (x,x) := by
  have pair (x y : X) : (if x≠y then J.mass (x,y) else 0)+(if x=y then J.mass (x,y) else 0)=J.mass (x,y) := by
    by_cases h : x=y <;> simp [h]
  have total := sum_congr (s₁:=univ) rfl (fun x _=>sum_congr (s₁:=univ) rfl (fun y _=>pair x y))
  rw [←Fintype.sum_prod_type] at total
  simp only [sum_add_distrib] at total
  have diag (x : X) : (∑y,if x=y then J.mass (x,y) else 0)=J.mass (x,x) := by simp
  simp only [Fintype.sum_prod_type] at total
  change _=_ at total
  simp only [diag] at total
  have norm := J.total
  rw [Fintype.sum_prod_type] at norm
  simp only [mismatch,eventMass,sum_filter,Fintype.sum_prod_type]
  linarith

theorem Couples.diagonal_le {J : Law (X×X)} {P Q : Law X} (h : Couples J P Q) (x : X) :
    J.mass (x,x)≤diagonal P Q x := by
  apply le_min
  · rw [←h.1,fst_mass]; exact single_le_sum (fun y _=>J.nonneg (x,y)) (mem_univ x)
  · rw [←h.2,snd_mass]; exact single_le_sum (fun y _=>J.nonneg (y,x)) (mem_univ x)

theorem Couples.maximal_iff {J : Law (X×X)} {P Q : Law X} (h : Couples J P Q) :
    mismatch J=tv P Q ↔ ∀x,J.mass (x,x)=diagonal P Q x := by
  rw [mismatch_eq]
  have ov := overlap_eq P Q
  constructor
  · intro eq x
    have zero : ∑y,(diagonal P Q y-J.mass (y,y))=0 := by rw [sum_sub_distrib]; linarith
    have term := (sum_eq_zero_iff_of_nonneg (fun y _=>sub_nonneg.mpr (h.diagonal_le y))).mp zero x (mem_univ x)
    linarith
  · intro eq
    rw [sum_congr rfl (fun x _=>eq x)]
    linarith

/-- Normalize a row of nonnegative residual mass. A null row has an arbitrary
law since its coefficient in the coupling is zero. -/
def normalized (d : X→ℝ) (pos : ∀x,0≤d x) (fallback : Law X) : Law X :=
  if h : (∑x,d x)=0 then fallback else
    ⟨fun x=>d x/(∑a,d a),fun x=>div_nonneg (pos x) (sum_nonneg fun y _=>pos y),by simp [←sum_div,h]⟩

theorem normalized_mass (d : X→ℝ) (pos : ∀x,0≤d x) (R : Law X) (x : X) :
    (∑a,d a)*(normalized d pos R).mass x=d x := by
  by_cases zero : (∑a,d a)=0
  · rw [zero,zero_mul,(sum_eq_zero_iff_of_nonneg (fun a _=>pos a)).mp zero x (mem_univ x)]
  · simp [normalized,zero]; field_simp

/-- A finite coupling attaining the total variation distance (Proposition 6.12). -/
theorem proposition6_12 (P Q : Law X) : ∃J : Law (X×X),Couples J P Q ∧ mismatch J=tv P Q := by
  let d := diagonal P Q
  let u (x : X) := P.mass x-d x
  let v (x : X) := Q.mass x-d x
  have up (x : X) : 0≤u x := sub_nonneg.mpr (min_le_left ..)
  have vp (x : X) : 0≤v x := sub_nonneg.mpr (min_le_right ..)
  let R := normalized v vp Q
  have tot : ∑x,u x=∑x,v x := by simp [u,v,sum_sub_distrib,P.total,Q.total]
  let m (x y : X) := (if x=y then d x else 0)+u x*R.mass y
  have row (x : X) : ∑y,m x y=P.mass x := by simp [m,sum_add_distrib,←mul_sum,R.total,u]
  have col (y : X) : ∑x,m x y=Q.mass y := by
    simp only [m,sum_add_distrib,←sum_mul,tot]
    rw [normalized_mass v vp Q]
    simp [v]
  let J : Law (X×X) := ⟨fun z=>m z.1 z.2,fun z=>add_nonneg
    (by split <;> first | exact le_min (P.nonneg _) (Q.nonneg _) | exact le_rfl)
    (mul_nonneg (up _) (R.nonneg _)),by simpa [Fintype.sum_prod_type,row] using P.total⟩
  have couples : Couples J P Q := ⟨Law.ext_mass (fun x=>(fst_mass J x).trans (row x)),
    Law.ext_mass (fun y=>(snd_mass J y).trans (col y))⟩
  refine ⟨J,couples,couples.maximal_iff.mpr (fun x=>le_antisymm (couples.diagonal_le x) ?_)⟩
  change d x≤m x x
  simp [m,mul_nonneg (up x) (R.nonneg x)]

end
end ColorfulKK
