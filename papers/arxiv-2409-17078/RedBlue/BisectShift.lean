import RedBlue.BisectLine

namespace RedBlue
open ConvexHoles Finset
open scoped Classical
noncomputable section

private theorem count_insert {α : Type*} [DecidableEq α] (S : Finset α) {x : α} (out : x∉S) (p : α→Prop) [DecidablePred p] :
    ((insert x S).filter p).card = (S.filter p).card + (if p x then 1 else 0) := by
  by_cases h : p x <;> simp [filter_insert,h,out]

/-- When the number of other red points is even, temporarily omit one of
them. A small tilt moves the point that was at the median to the opposite
side of the omitted point, keeping both new sides equal. -/
theorem bisect_even_others {P S : Finset (Space 2)} (gp : GeneralPosition P)
    {a : Space 2} (ha : a∈P) (sub : S⊆P) (notA : a∉S) {k : ℕ} (size : S.card=2*k+2) :
    ∃ L : Space 2 →ₗ[ℝ] ℝ, L≠0 ∧ (∀ x∈P, x≠a → L x≠L a) ∧
      (S.filter (fun x => L x<L a)).card=k+1 ∧
      (S.filter (fun x => L a<L x)).card=k+1 := by
  obtain ⟨w,hw⟩ := card_pos.mp (show 0<S.card by omega)
  let T := S.erase w
  have tsub : T⊆S := erase_subset ..
  have ts : T.card=2*k+1 := by simp [T,card_erase_of_mem hw,size]
  obtain ⟨L,q,_,hq,tie,unique,low,high⟩ := bisect_odd_others gp ha (tsub.trans sub)
    (fun h => notA (tsub h)) ts
  have wa : w≠a := fun e => notA (e ▸ hw)
  have qa : q≠a := fun e => notA (e ▸ tsub hq)
  have qw : q≠w := (mem_erase.mp hq).1
  have wn : L w≠L a := fun e => (unique w (sub hw) e).elim wa qw.symm
  obtain ⟨J,jinj⟩ := separating_functional P
  have jneq : J q-J a≠0 := sub_ne_zero.mpr fun e => qa (jinj (sub (tsub hq)) ha e)
  let K := ((L a-L w)/(J q-J a)) • J
  have kj : K q-K a=L a-L w := by
    change (L a-L w)/(J q-J a)*(J q) - (L a-L w)/(J q-J a)*(J a) = _
    rw [←mul_sub,div_mul_cancel₀ _ jneq]
  obtain ⟨t,tp,preserve⟩ := tilt_line P a L K
  let F := L + t • K
  have qt : F q-F a=t*(L a-L w) := by
    change L q + t*K q - (L a+t*K a)=_
    rw [tie,←kj]; ring
  have nq : F q≠F a := sub_ne_zero.mp (qt ▸ mul_ne_zero tp.ne' (sub_ne_zero.mpr wn.symm))
  have stable {x} (hx : x∈P) (xa : x≠a) (xq : x≠q) :
      (F x<F a ↔ L x<L a) ∧ (F a<F x ↔ L a<L x) := by
    have h : L x≠L a := fun e => (unique x hx e).elim xa xq
    obtain ⟨l,r⟩ := preserve x hx
    rcases lt_or_gt_of_ne h with neg|pos
    · have fl : F x<F a := l neg
      simp [fl,neg,fl.not_gt,neg.not_gt]
    · have fr : F a<F x := r pos
      simp [fr,pos,fr.not_gt,pos.not_gt]
  have avoid (x) (hx : x∈P) (xa : x≠a) : F x≠F a := by
    by_cases xq : x=q
    · exact xq ▸ nq
    · have h : L x≠L a := fun e => (unique x hx e).elim xa xq
      exact (lt_or_gt_of_ne h).elim (fun e => ((stable hx xa xq).1.mpr e).ne)
        (fun e => ((stable hx xa xq).2.mpr e).ne')
  have fnz : F≠0 := fun e => nq (by simp [e])
  let U := T.erase q
  have inU {x} (hx : x∈U) : x∈P ∧ x≠a ∧ x≠q := by
    obtain ⟨xq,xt⟩ := mem_erase.mp hx
    exact ⟨sub (tsub xt),fun e => notA (e ▸ tsub xt),xq⟩
  have leq := U.filter_congr (p:=fun x => F x<F a) (q:=fun x => L x<L a)
    (fun x hx => (stable (inU hx).1 (inU hx).2.1 (inU hx).2.2).1)
  have heq := U.filter_congr (p:=fun x => F a<F x) (q:=fun x => L a<L x)
    (fun x hx => (stable (inU hx).1 (inU hx).2.1 (inU hx).2.2).2)
  change (U.filter _).card=k at low high
  have qout : q∉U := by simp [U]
  have wout : w∉insert q U := by rw [show insert q U=T from insert_erase hq]; simp [T]
  have eqS : S=insert w (insert q U) := by rw [show insert q U=T from insert_erase hq]; exact (insert_erase hw).symm
  refine ⟨F,fnz,avoid,?_⟩
  rw [eqS]
  simp only [count_insert _ wout,count_insert _ qout,leq,heq,low,high]
  rcases lt_or_gt_of_ne wn with wn|wp
  · have fw := (stable (sub hw) wa qw.symm).1.mpr wn
    have fq : F a<F q := sub_pos.mp (qt ▸ mul_pos tp (sub_pos.mpr wn))
    simp [fw,fq,fw.not_gt,fq.not_gt]
  · have fw := (stable (sub hw) wa qw.symm).2.mpr wp
    have fq : F q<F a := sub_neg.mp (qt ▸ mul_neg_of_pos_of_neg tp (sub_neg.mpr wp))
    simp [fw,fq,fw.not_gt,fq.not_gt]

end
end RedBlue
