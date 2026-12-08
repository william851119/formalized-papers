import TightJoints.WeightedIntegers
import Mathlib.Analysis.SpecificLimits.Basic

namespace TightJoints.Varieties
open Finset Filter Real SetTheory Curves Multiplicity
open scoped Classical Topology
noncomputable section
variable {P L : Type*} [Fintype P] [Fintype L] {r : ℕ}

private def total (t : ℝ) (marks : P→Finset L) (w : L→ℝ) :=
  ∑ p,(∏ l∈marks p,w l)^t

private def classTotal (m : Fin r→ℕ) (color : L→Fin r) (deg w : L→ℝ) :=
  ∏ i,(∑ l∈univ.filter (fun l=>color l=i),w l*deg l)^(m i)

omit [Fintype L] in
private theorem total_scale (s : ℕ) (t : ℝ) (marks : P→Finset L) (arity : ∀p,(marks p).card=s)
    (w : L→ℝ) (nonneg : ∀l,0≤w l) (x : ℝ) (xp : 0≤x) :
    total t marks (fun l=>x*w l)=(x^s)^t*total t marks w := by
  simp only [total,prod_mul_distrib,prod_const,arity,mul_sum]
  exact sum_congr rfl (fun p _=>mul_rpow (pow_nonneg xp s) (prod_nonneg fun l _=>nonneg l))

private theorem class_scale (m : Fin r→ℕ) (color : L→Fin r) (deg w : L→ℝ) (x : ℝ) :
    classTotal m color deg (fun l=>x*w l)=x^(order m)*classTotal m color deg w := by
  simp only [classTotal,mul_assoc,←mul_sum,mul_pow,prod_mul_distrib,prod_pow_eq_pow_sum,order]

private def copies (n : ℕ) (x : ℝ) : ℕ := ⌊((n:ℝ)+1)*x⌋₊+1

private theorem normalized_limit (x : ℝ) (nonneg : 0≤x) :
    Tendsto (fun n : ℕ=>(((n:ℝ)+1)⁻¹)*(copies n x:ℝ)) atTop (𝓝 x) := by
  have bound (n : ℕ) : x≤(((n:ℝ)+1)⁻¹)*(copies n x:ℝ) ∧
      (((n:ℝ)+1)⁻¹)*(copies n x:ℝ)≤x+1/((n:ℝ)+1) := by
    have pos : 0<(n:ℝ)+1 := by positivity
    have expr := mul_nonneg pos.le nonneg
    have lower := Nat.lt_floor_add_one (((n:ℝ)+1)*x)
    have upper := Nat.floor_le expr
    simp only [copies,Nat.cast_add,Nat.cast_one,inv_mul_eq_div]
    constructor
    · exact (le_div_iff₀ pos).mpr (by linarith [mul_comm x ((n:ℝ)+1)])
    · apply (div_le_iff₀ pos).mpr
      calc
        _ ≤ ((n:ℝ)+1)*x+1 := by linarith only [upper]
        _ = _ := by rw [add_mul x,div_mul_cancel₀ _ pos.ne',mul_comm x]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using (tendsto_const_nhds (x:=x)).add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)))
    (fun n=>(bound n).1) (fun n=>(bound n).2)

private theorem limit_from_integers (s : ℕ) (large : 1<s) (m : Fin r→ℕ) (slots : order m=s)
    (marks : P→Finset L) (arity : ∀p,(marks p).card=s) (color : L→Fin r) (deg : L→ℝ)
    (dp : ∀l,0≤deg l) (C : ℝ) (w : L→ℝ) (wp : ∀l,0≤w l)
    (integer : ∀ a : L→ℕ,(∀l,0<a l) →
      total (((s:ℝ)-1)⁻¹) marks (fun l=>(a l:ℝ)) ≤
        C*(classTotal m color deg (fun l=>(a l:ℝ)))^(((s:ℝ)-1)⁻¹)) :
    total (((s:ℝ)-1)⁻¹) marks w ≤ C*(classTotal m color deg w)^(((s:ℝ)-1)⁻¹) := by
  let t := ((s:ℝ)-1)⁻¹
  have hs : (1:ℝ)<s := by exact_mod_cast large
  have ht : 0≤t := inv_nonneg.mpr (sub_nonneg.mpr hs.le)
  let a (n : ℕ) (l : L) := copies n (w l)
  let x (n : ℕ) := ((n:ℝ)+1)⁻¹
  let u (n : ℕ) (l : L) := x n*(a n l:ℝ)
  have converge (l) : Tendsto (fun n=>u n l) atTop (𝓝 (w l)) := normalized_limit (w l) (wp l)
  have est (n) : total t marks (u n)≤C*(classTotal m color deg (u n))^t := by
    have xp : 0≤x n := by dsimp [x]; positivity
    have an (l) : 0≤(a n l:ℝ) := Nat.cast_nonneg _
    have ck : 0≤classTotal m color deg (fun l=>(a n l:ℝ)) :=
      prod_nonneg fun i _=>pow_nonneg (sum_nonneg fun l _=>mul_nonneg (an l) (dp l)) _
    have initial := integer (a n) (fun l=>Nat.succ_pos _)
    dsimp only [u]
    rw [total_scale s t marks arity _ an _ xp,class_scale,slots,mul_rpow (pow_nonneg xp _) ck]
    simpa only [mul_left_comm] using mul_le_mul_of_nonneg_left initial (rpow_nonneg (pow_nonneg xp s) t)
  apply le_of_tendsto_of_tendsto' (b:=atTop) (f:=fun n=>total t marks (u n)) (g:=fun n=>C*(classTotal m color deg (u n))^t) _ _ est
  · exact tendsto_finsetSum _ (fun p _=>(tendsto_finsetProd _ (fun l _=>converge l)).rpow_const (Or.inr ht))
  · exact ((tendsto_finsetProd _ (fun i _=>(tendsto_finsetSum _ (fun l _=>(converge l).mul_const (deg l))).pow
      (m i))).rpow_const (Or.inr ht)).const_mul C

/-- Corollary 6.7, first for positive integral weights by independent copies,
then for real nonnegative weights by homogeneity and continuity. -/
theorem corollary6_7 {k m : Fin r→ℕ} (large : 1<order m) (mp : ∀i,0<m i) :
    WeightedBound k m := by
  intro K P L _ _ _ point inj W color dim marks edges w wp
  have arity (p) := edge_arity W color m (point p) ⟨marks p,edges p⟩
  apply limit_from_integers (order m) large m rfl marks arity color (fun l=>(W l).degree)
    (fun l=>Nat.cast_nonneg _) _ w wp
  exact weighted_integer large mp point inj W color dim marks edges

end
end TightJoints.Varieties
