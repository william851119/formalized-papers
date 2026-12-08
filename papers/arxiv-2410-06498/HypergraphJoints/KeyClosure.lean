import HypergraphJoints.BalanceObjective
import HypergraphJoints.Allocation
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Sequences

namespace HypergraphJoints.Pattern.Configuration
open Finset Filter Real
open scoped Classical Topology
noncomputable section
variable {d r : ℕ} {K P : Type*} [Field K] [Fintype P] {H : Pattern d r}
    {L : Fin r→Type*} [∀i,Fintype (L i)] (C : Configuration K H P L)

omit [∀i,Fintype (L i)] in
private theorem entry_le_one {w W b} (A : Allocates C w W b) (p i l) : b p i l≤1 := by
  apply (single_le_sum (fun x _=>A.nonneg x i l) (mem_univ p)).trans ((A.flat i l).trans ?_)
  exact inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr (Nat.factorial_pos _))

/-- Compactness for the allocation when edge and point weights approach zero.
Factors corresponding to a zero limiting weight can be bounded by one before
taking a limit, which also handles an allocation entry converging to zero. -/
theorem allocation_limit {w : H.Edge→ℝ} (hw : H.Covers w) (hd : 0<d)
    (q : ℕ→H.Edge→ℝ) (cw : ∀e,Tendsto (fun n=>q n e) atTop (𝓝 (w e)))
    (covered : ∀n,H.Covers (q n)) {W : P→ℝ} (Q : ℕ→P→ℝ)
    (cp : ∀p,Tendsto (fun n=>Q n p) atTop (𝓝 (W p)))
    (B : ℕ→P→(i : Fin r)→L i→ℝ) (A : ∀n,Allocates C (q n) (Q n) (B n)) :
    ∃b,Allocates C w W b := by
  let x (n : ℕ) (z : P × (Σi,L i)) := B n z.1 z.2.1 z.2.2
  have box (n) : x n ∈ Set.Icc (0 : P × (Σi,L i)→ℝ) (fun _=>1) :=
    ⟨fun z=>(A n).nonneg ..,fun z=>entry_le_one C (A n) ..⟩
  obtain ⟨y,hy,φ,inc,lim⟩:=isCompact_Icc.tendsto_subseq box
  let b (p i l) := y (p,⟨i,l⟩)
  have bl (p i l) : Tendsto (fun n=>B (φ n) p i l) atTop (𝓝 (b p i l)) :=
    tendsto_pi_nhds.mp lim (p,⟨i,l⟩)
  have ql (e) := (cw e).comp inc.tendsto_atTop
  have wl (p) := (cp p).comp inc.tendsto_atTop
  have total : Tendsto (fun n=>H.total (q (φ n))) atTop (𝓝 (H.total w)) :=
    tendsto_finsetSum univ (fun e _=>ql e)
  have den := sub_pos.mpr (H.one_lt_total hw hd)
  have exponent : Tendsto (fun n=>1/(H.total (q (φ n))-1)) atTop (𝓝 (1/(H.total w-1))) :=
    by simpa only [Pi.div_def] using (tendsto_const_nhds (x:=(1:ℝ))).div (total.sub_const 1) den.ne'
  refine ⟨b,fun p i l=>hy.1 (p,⟨i,l⟩),?_,?_,?_⟩
  · intro p i l off
    exact tendsto_nhds_unique (bl p i l) (by simp only [fun n=>(A n).off p i l off]; exact tendsto_const_nhds)
  · intro p T forms
    let u (n : ℕ) (e : H.Edge) : ℝ := if w e=0 then 1 else B (φ n) p e.1 (T e)
    have factors (e : H.Edge) : Tendsto (fun n=>(u n e)^(q (φ n) e)) atTop (𝓝 ((b p e.1 (T e))^(w e))) := by
      by_cases h : w e=0
      · simp [u,h]
      · simpa only [u,if_neg h,Function.comp_apply] using
          (bl p e.1 (T e)).rpow (ql e) (Or.inr ((hw.nonneg e).lt_of_ne' h))
    have product := (tendsto_finsetProd univ (fun e _=>factors e)).rpow exponent (Or.inr (one_div_pos.mpr den))
    apply le_of_tendsto_of_tendsto' (wl p) product
    intro n
    apply ((A (φ n)).joint p T forms).trans
    apply rpow_le_rpow (prod_nonneg fun e _=>rpow_nonneg ((A _).nonneg ..) _) _
      (one_div_pos.mpr (sub_pos.mpr (H.one_lt_total (covered _) hd))).le
    apply prod_le_prod (fun e _=>rpow_nonneg ((A _).nonneg ..) _)
    intro e _
    apply rpow_le_rpow ((A _).nonneg ..) _ ((covered _).nonneg _)
    dsimp only [u]
    split_ifs
    · exact entry_le_one C (A _) ..
    · exact le_rfl
  · intro i l
    exact le_of_tendsto_of_tendsto' (tendsto_finsetSum univ (fun p _=>bl p i l)) tendsto_const_nhds
      (fun n=>(A (φ n)).flat i l)

/-- Approximate the given covering from above and mix the normalized joint
weights with the uniform distribution by an amount tending to zero. -/
theorem key_of_positive (hd : 0<d)
    (positive : ∀q : H.Edge→ℝ, H.Covers q → (∀e,0<q e) →
      ∀Q : P→ℝ,(∀p,0<Q p) → (∑p,Q p)≤(d.factorial:ℝ)⁻¹ → ∃b,Allocates C q Q b)
    {w : H.Edge→ℝ} (hw : H.Covers w) : KeyInequality C w := by
  intro W wn mass
  cases isEmpty_or_nonempty P with
  | inl empty =>
    have h : (0:ℝ)<(d.factorial:ℝ)⁻¹ := by positivity
    simp only [Fintype.sum_empty] at mass
    exact (h.ne' mass.symm).elim
  | inr live =>
    let ε (n : ℕ) : ℝ := 1/((n:ℝ)+1)
    have ep (n) : 0<ε n := by dsimp [ε]; positivity
    have el : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    let q (n : ℕ) (e : H.Edge) := w e+ε n
    have qp (n e) : 0<q n e := add_pos_of_nonneg_of_pos (hw.nonneg _) (ep _)
    have cov (n) : H.Covers (q n) := by
      refine ⟨fun e=>(qp n e).le,fun j=>(hw.cover j).trans ?_⟩
      apply sum_le_sum
      intro e _
      split_ifs
      · exact le_add_of_nonneg_right (ep _).le
      · exact le_rfl
    let N : ℝ := Fintype.card P
    have np : 0<N := Nat.cast_pos.mpr Fintype.card_pos
    let avg : ℝ := (d.factorial:ℝ)⁻¹/N
    have avp : 0<avg := div_pos (by positivity) np
    let Q (n : ℕ) (p : P) := (W p+ε n*avg)/(1+ε n)
    have wp (n p) : 0<Q n p := div_pos (add_pos_of_nonneg_of_pos (wn _) (mul_pos (ep _) avp)) (by linarith [ep n])
    have sumQ (n) : ∑p,Q n p=(d.factorial:ℝ)⁻¹ := by
      simp only [Q,←sum_div,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,mass]
      change (_ + N*(ε n*avg))/(1+ε n)=_
      dsimp only [avg]
      field_simp [np.ne',show 1+ε n≠0 by linarith [ep n]]
    choose B A using (fun n=>positive (q n) (cov n) (qp n) (Q n) (wp n) (sumQ n).le)
    apply C.allocation_limit hw hd q (fun e=>?_) cov Q (fun p=>?_) B A
    · simpa only [q,add_zero] using el.const_add (w e)
    · simpa only [Q,Pi.div_def,zero_mul,add_zero,div_one] using
        ((el.mul_const avg).const_add (W p)).div (el.const_add 1) (by norm_num : (1:ℝ)+0≠0)

end
end HypergraphJoints.Pattern.Configuration
