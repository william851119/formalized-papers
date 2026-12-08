import HypergraphJoints.AxisGrid
import Mathlib.Algebra.BigOperators.Field
import CliquePowers.EntropyConditionalLaw

namespace HypergraphJoints.Axis
open Finset Real CliquePowers.Entropy
open scoped Classical
noncomputable section
variable {I : Type*} [Fintype I]

def agree {d : ℕ} {V : Fin d→Type*} (s : Fin d→Prop) (x y : ∀j,V j) := ∀j,s j → x j=y j

private theorem cons_agree {d : ℕ} {V : Fin (d+1)→Type*} (s : Fin (d+1)→Prop)
    (h : V 0) (t : ∀j,V j.succ) (q : ∀j,V j) : agree s (Fin.cons h t) q ↔
    (s 0 → h=q 0) ∧ agree (fun j => s j.succ) t (Fin.tail q) := by
  simp [agree,Fin.forall_fin_succ,Fin.tail]

/-- The axis-parallel allocation with unit row normalization and unit flat capacities
from Section 6.3. Each unrestricted coordinate contributes its conditional probability. -/
theorem kernel_allocation (d : ℕ) (V : Fin d→Type*) [∀ j,Fintype (V j)]
    (s : I→Fin d→Prop) (w : I→ℝ) (big : 1<∑ i,w i)
    (cover : ∀ j, 1≤∑ i,if s i j then w i else 0) (P : Law (∀j,V j)) :
    ∃ b : I→(∀j,V j)→ℝ, (∀i x,0≤b i x) ∧
      (∀i q,(∑x,if agree (s i) x q then b i x else 0)≤1) ∧
      (∀x,(P.mass x)^((∑ i,w i)-1) ≤ ∏i,(b i x)^(w i)) := by
  induction d with
  | zero =>
    refine ⟨fun _ _ => 1,fun _ _ => zero_le_one,fun i q => ?_,fun x => ?_⟩
    · simp [agree]
    · simp only [one_rpow,prod_const_one]
      exact rpow_le_one (P.nonneg x) (P.mass_le_one x) (sub_pos.mpr big).le
  | succ d ih =>
    let U (j : Fin d) := V j.succ
    let tailMask (i : I) (j : Fin d) := s i j.succ
    let xOf (h : V 0) (t : ∀j,U j) := Fin.cons h t
    have reassoc (g : (∀j,V j)→ℝ) : (∑ x,g x)=∑ t : (∀j,U j),∑ h : V 0,g (xOf h t) := by
      rw [←Equiv.sum_comp (Fin.consEquiv V) g,Fintype.sum_prod_type,sum_comm]
      rfl
    let mass (t : ∀j,U j) := ∑ h : V 0,P.mass (xOf h t)
    have mt : (∑t,mass t)=1 := (reassoc P.mass).symm.trans P.total
    let Q : Law (∀j,U j) := ⟨mass,fun t => sum_nonneg (fun h _ => P.nonneg _),mt⟩
    obtain ⟨b,bn,cap,point⟩ := ih U tailMask (fun j => cover j.succ) Q
    let q (h : V 0) (t : ∀j,U j) := P.mass (xOf h t)/mass t
    have mn (t) : 0≤mass t := Q.nonneg t
    have part (h t) : P.mass (xOf h t) ≤ mass t := single_le_sum (fun j _ => P.nonneg (xOf j t)) (mem_univ h)
    have qn (h t) : 0≤q h t := div_nonneg (P.nonneg _) (mn t)
    have qsum (t) : (∑h,q h t)≤1 := by
      simp only [q,←sum_div]
      change mass t/mass t≤1
      exact div_self_le_one _
    let B (i : I) (x : ∀ j,V j) := b i (Fin.tail x) * (if s i 0 then 1 else q (x 0) (Fin.tail x))
    have atCons (i h t) : B i (xOf h t) = b i t * (if s i 0 then 1 else q h t) := by simp [B,xOf]
    refine ⟨B,fun i x => mul_nonneg (bn _ _) (by split <;> first | exact zero_le_one | exact qn _ _),?_,?_⟩
    · intro i x
      rw [reassoc]
      apply le_trans _ (cap i (Fin.tail x))
      apply sum_le_sum
      intro t _
      simp only [xOf,cons_agree,show ∀h, B i (Fin.cons h t)=b i t*(if s i 0 then 1 else q h t) from fun h => atCons i h t]
      by_cases hit : agree (tailMask i) t (Fin.tail x)
      · by_cases fixed : s i 0
        · simp [tailMask] at hit
          simp [hit,fixed,tailMask]
        · simp only [tailMask] at hit
          simp [fixed,hit,tailMask,←mul_sum]
          exact mul_le_of_le_one_right (bn _ _) (qsum _)
      · simp only [tailMask] at hit
        simp [hit,tailMask]
    · intro x
      let t := Fin.tail x
      let h := x 0
      have reconstruct : xOf h t=x := Fin.cons_self_tail x
      rcases (P.nonneg x).eq_or_lt with zero|pos
      · rw [←zero,zero_rpow (sub_pos.mpr big).ne']
        exact prod_nonneg (fun i _ => rpow_nonneg (mul_nonneg (bn _ _) (by split <;> first | exact zero_le_one | exact qn _ _)) _)
      have mp : 0<mass t := (reconstruct ▸ pos).trans_le (part h t)
      have qp : 0<q h t := div_pos (reconstruct ▸ pos) mp
      have small : q h t≤1 := (div_le_one mp).mpr (part h t)
      have decomp : P.mass x=mass t*q h t := by simp only [q,reconstruct]; field_simp
      let e (i : I) := if s i 0 then 0 else w i
      have ecap : (∑i,e i)≤(∑i,w i)-1 := by
        have split (i : I) : w i=(if s i 0 then w i else 0)+e i := by by_cases h : s i 0 <;> simp [h,e]
        have total := sum_congr (s₁:=(univ : Finset I)) rfl (fun i _ => split i)
        rw [sum_add_distrib] at total
        linarith only [total,cover 0]
      have mult (i : I) : (B i x)^(w i) = (b i t)^(w i) * (q h t)^(e i) := by
        rw [←reconstruct,atCons]
        by_cases fixed : s i 0
        · simp [fixed,e]
        · simp [fixed,e,mul_rpow (bn i t) (qn h t)]
      rw [decomp,mul_rpow mp.le qp.le,prod_congr rfl (fun i _ => mult i),prod_mul_distrib,←Real.rpow_sum_of_pos qp]
      exact mul_le_mul (point t) (rpow_le_rpow_of_exponent_ge qp small ecap) (rpow_nonneg qp.le _)
        (prod_nonneg (fun i _ => rpow_nonneg (bn i t) _))

end
end HypergraphJoints.Axis
