import TightJoints.Structural.Precision

namespace TightJoints.Structural
open KKEntropy.Joints Kakeya MvPolynomial Finset
open scoped Classical
noncomputable section
variable {K P L : Type*} [Field K] [Fintype P] [Fintype L] {d : ℕ}
    {C : Configuration K P L d}

private theorem real_sub_le_cast (x y : ℕ) : (x:ℝ)-y≤((x-y:ℕ):ℝ) := by
  by_cases h : y≤x
  · rw [Nat.cast_sub h]
  · rw [Nat.sub_eq_zero_of_le (by omega)]
    simp only [Nat.cast_zero,sub_nonpos]
    exact_mod_cast (show x≤y by omega)

theorem Precision.remote_upper {M : ℝ} (pr : Precision d M) (tight : Tight C M)
    (hd : 0<d) (nontrivial : (d:ℝ)<M) {n : ℕ} {f : Poly (Fin d) K}
    (degree : f.totalDegree≤n) (jets : ∀v,Vanishes ⌈((1-pr.ε)*d/M)*n⌉₊ (C.point v) f)
    (q : P) (i j : Fin d) (ne : j≠i) (b : Exponent d) (bi : b i=0)
    (nonzero : transverseRestriction (C:=C) q i b f≠0)
    (size : (b.degree:ℝ)≤((d:ℝ)-1)*(1/M+pr.localError)*n) :
    (b j:ℝ)≤(1/M+pr.remoteUpper)*n := by
  let k := ⌈((1-pr.ε)*d/M)*n⌉₊
  let v := ⌈lineSlope d M pr.ε*n⌉₊
  let l := C.pick q i
  have nless : b.degree≤n := by
    by_contra! h
    exact nonzero (by change lineRestriction _ _ (hasse b (pull _ f))=0
                      rw [hasse_eq_zero_of_totalDegree_lt _ _ (((degree_pull ..).trans degree).trans_lt h),map_zero])
  have card := tight.line_size hd l
  have live : 1≤(C.linePoints l).card := by
    exact_mod_cast (show (1:ℝ)≤(C.linePoints l).card by linarith)
  have neg := transverse_root_count tight hd nontrivial degree rfl jets q i j ne b bi nonzero
  have upper : (M-d)*((k-b.degree:ℕ):ℝ)+((v-(b.degree-b j):ℕ):ℝ)≤n-b.degree := by
    change (((C.linePoints l).card-1)*(k-b.degree)+(v-(b.degree-b j)):ℕ)≤(n-b.degree:ℕ) at neg
    have base : (((C.linePoints l).card-1:ℕ):ℝ)*((k-b.degree:ℕ):ℝ)+((v-(b.degree-b j):ℕ):ℝ)≤
        ((n-b.degree:ℕ):ℝ) := by exact_mod_cast neg
    rw [Nat.cast_sub live,Nat.cast_one,Nat.cast_sub nless] at base
    simpa only [card,add_sub_cancel_right] using base
  have bdeg : b j≤b.degree := by rw [Finsupp.degree_eq_sum]; exact single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ j)
  have lhs₁ : ((1-pr.ε)*d/M)*n-b.degree≤((k-b.degree:ℕ):ℝ) :=
    (sub_le_sub_right (Nat.le_ceil _) _).trans (real_sub_le_cast ..)
  have lhs₂ := (sub_le_sub_right (Nat.le_ceil (lineSlope d M pr.ε*n)) ((b.degree-b j:ℕ):ℝ)).trans
    (real_sub_le_cast v (b.degree-b j))
  rw [Nat.cast_sub bdeg] at lhs₂
  have avail := add_le_add (mul_le_mul_of_nonneg_left lhs₁ (sub_nonneg.mpr nontrivial.le)) lhs₂
  have paid := avail.trans upper
  have size' := mul_le_mul_of_nonneg_left size (sub_nonneg.mpr nontrivial.le)
  have Mpos := (Nat.cast_pos.mpr hd).trans nontrivial
  have identity : (1/M+pr.remoteUpper)*n =
      n-(M-d)*(((1-pr.ε)*d/M)*n)+(M-d)*(((d:ℝ)-1)*(1/M+pr.localError)*n)
      -lineSlope d M pr.ε*n := by
    rw [pr.remote_eq,pr.level_eq,lineSlope]
    field_simp [Mpos.ne',(sub_pos.mpr nontrivial).ne']
    ring
  rw [identity]
  linarith

/-- All transverse exponents in the other joint's expansion have the common
lower bound used for divisibility by each of its transverse variables. -/
theorem Precision.remote_lower {M : ℝ} (pr : Precision d M) (tight : Tight C M)
    (hd : 0<d) (nontrivial : (d:ℝ)<M) {n : ℕ} {f : Poly (Fin d) K}
    (degree : f.totalDegree≤n) (jets : ∀v,Vanishes ⌈((1-pr.ε)*d/M)*n⌉₊ (C.point v) f)
    (q : P) (i j : Fin d) (ji : j≠i) (b : Exponent d) (bi : b i=0)
    (nonzero : transverseRestriction (C:=C) q i b f≠0)
    (left : ((d:ℝ)-1)*(1/M-pr.localError)*n≤b.degree)
    (right : (b.degree:ℝ)≤((d:ℝ)-1)*(1/M+pr.localError)*n) :
    (1/M-pr.remoteError)*n≤b j := by
  let T := ((univ : Finset (Fin d)).erase i).erase j
  have jm : j∈(univ : Finset (Fin d)).erase i := mem_erase.mpr ⟨ji,mem_univ _⟩
  have d2 : 2≤d := by
    have := card_le_card (show ({i,j} : Finset (Fin d))⊆univ from subset_univ _)
    simpa [card_insert_of_notMem,Ne.symm ji] using this
  have count : (T.card:ℝ)=d-2 := by
    rw [show T.card=d-1-1 by simp [T,card_erase_of_mem jm],Nat.cast_sub (by omega : 1≤d-1),
      Nat.cast_sub hd,Nat.cast_one]
    ring
  have sum := sum_le_sum (s:=T) (fun x hx => pr.remote_upper tight hd nontrivial degree jets q i x
    ((mem_erase.mp (mem_erase.mp hx).2).1) b bi nonzero right)
  rw [sum_const,nsmul_eq_mul,count,←Nat.cast_sum] at sum
  have decomp : b.degree=(∑x∈T,b x)+b j := by
    rw [Finsupp.degree_eq_sum,sum_erase_add _ _ jm]
    simpa [bi] using (sum_erase_add univ b (mem_univ i)).symm
  have cast := congrArg (Nat.cast : ℕ→ℝ) decomp
  rw [Nat.cast_add] at cast
  have room := mul_nonneg (add_nonneg pr.local_nonneg (add_nonneg pr.upper_nonneg pr.upper_nonneg))
    (Nat.cast_nonneg n)
  rw [pr.total_eq]
  nlinarith only [left,sum,cast,room]

end
end TightJoints.Structural
