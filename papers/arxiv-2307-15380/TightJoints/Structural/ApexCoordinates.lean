import TightJoints.Structural.Multiplicity

namespace TightJoints.Structural
open KKEntropy.Joints Kakeya MvPolynomial Finset
open scoped Classical
noncomputable section
variable {K P L : Type*} [Field K] [Fintype P] [Fintype L] {d : ℕ}
    {C : Configuration K P L d}

private theorem coordinate_le_degree (a : Exponent d) (i : Fin d) : a i≤a.degree := by
  rw [Finsupp.degree_eq_sum]
  exact single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i)

/-- Summing the d facets bounding a retained jet gives the upper bound on its
total order used in the choice of the top homogeneous layer. -/
theorem order_le_apex {M : ℝ} (tight : Tight C M) (hd : 0<d) {n : ℕ}
    (q : P) {a : Exponent d} (ha : a∈C.tests n (fun _ => 1) q) :
    (a.degree:ℝ)≤(d:ℝ)*n/M := by
  have facets (i : Fin d) : (a.degree:ℝ)+(M-d)*(a i)≤n := by
    have h := (mem_filter.mp ha).2 i
    have card := tight.line_size hd (C.pick q i)
    have live : 1≤(C.linePoints (C.pick q i)).card := by
      apply card_pos.mpr
      exact ⟨q,(C.mem_linePoints ..).mpr ((C.mem_star ..).mpr ⟨i,rfl⟩)⟩
    simp only [previous,priority,div_one,mul_one,add_sub_cancel,Nat.ceil_natCast,
      sum_const,nsmul_eq_mul] at h
    have real : ((C.linePoints (C.pick q i)).card:ℝ)*a.degree≤
        n+(((C.linePoints (C.pick q i)).card-1:ℕ):ℝ)*((a.degree-a i:ℕ):ℝ) := by exact_mod_cast h
    rw [Nat.cast_sub live,Nat.cast_sub (coordinate_le_degree a i),
      Nat.cast_one,card] at real
    nlinarith only [real]
  have all := sum_le_sum (s:=univ) (fun i _ => facets i)
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,←mul_sum,
    ←Nat.cast_sum,←Finsupp.degree_eq_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at all
  apply (le_div_iff₀ ((Nat.cast_pos.mpr hd).trans_le tight.range)).mpr
  linarith

/-- The line root count in the joint coordinates gives the same transverse
order bound at every nonzero jet, including jets outside the list of tests. -/
theorem transverse_order {M ε : ℝ} (tight : Tight C M) (hd : 0<d) (nontrivial : (d:ℝ)<M)
    {n : ℕ} {f : Poly (Fin d) K} (deg : f.totalDegree≤n)
    (jets : ∀q,Vanishes ⌈((1-ε)*d/M)*n⌉₊ (C.point q) f)
    {q : P} {a : Exponent d} (nz : C.jet q a f≠0) (i : Fin d) :
    lineSlope d M ε*n≤(a.degree:ℝ)-a i := by
  by_contra! small
  rw [←Nat.cast_sub (coordinate_le_degree a i)] at small
  have many := count_of_order_lt tight hd nontrivial (C.pick q i) (Nat.le_ceil _) small
  apply nz (C.jet_zero_of_line q a i _ deg jets ?_)
  simpa using many

/-- Lemma 4.6 with an explicit error. If the total order differs from dn/M by at
most e·n, then every coordinate differs from n/M by at most
(e+d(e+εd(M−d+1)/(M(M−d))))·n. -/
theorem lemma4_6 {M ε e : ℝ} (tight : Tight C M) (hd : 0<d)
    (nontrivial : (d:ℝ)<M) (eps : 0≤ε) (err : 0≤e) {n : ℕ} {f : Poly (Fin d) K}
    (deg : f.totalDegree≤n) (jets : ∀q,Vanishes ⌈((1-ε)*d/M)*n⌉₊ (C.point q) f)
    {q : P} {a : Exponent d} (nz : C.jet q a f≠0)
    (close : |(a.degree:ℝ)-(d:ℝ)*n/M|≤e*n) (i : Fin d) :
    |(a i:ℝ)-n/M|≤(e+d*(e+d*(M-d+1)/(M*(M-d))*ε))*n := by
  let η := d*(M-d+1)/(M*(M-d))*ε
  have mp := (Nat.cast_pos.mpr hd).trans nontrivial
  have ηp : 0≤η := mul_nonneg (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (by linarith))
    (mul_nonneg mp.le (sub_nonneg.mpr nontrivial.le))) eps
  have bounds := abs_le.mp close
  have upper (j : Fin d) : (a j:ℝ)≤n/M+(e+η)*n := by
    have u := transverse_order tight hd nontrivial deg jets nz j
    change (((d:ℝ)-1)/M-η)*n≤(a.degree:ℝ)-a j at u
    have rewrite : ((d:ℝ)-1)/M*n=(d:ℝ)*n/M-n/M := by ring
    rw [sub_mul,rewrite] at u
    linarith
  let T := (univ : Finset (Fin d)).erase i
  have other := sum_le_sum (s:=T) (fun j _ => upper j)
  have decomp : a.degree=(∑ j∈T,a j)+a i := by
    rw [Finsupp.degree_eq_sum,sum_erase_add _ _ (mem_univ _)]
  have tc : T.card=d-1 := by simp [T]
  rw [sum_const,tc,nsmul_eq_mul,Nat.cast_sub hd,Nat.cast_one,←Nat.cast_sum] at other
  have da := congrArg (Nat.cast : ℕ→ℝ) decomp
  rw [Nat.cast_add] at da
  have hdn : (d:ℝ)*n/M=(d:ℝ)*(n/M) := by ring
  rw [hdn] at bounds
  have big : 0≤((d:ℝ)-1)*((e+η)*n) :=
    mul_nonneg (by exact sub_nonneg.mpr (by exact_mod_cast hd : (1:ℝ)≤d))
      (mul_nonneg (add_nonneg err ηp) (Nat.cast_nonneg _))
  have pn := mul_nonneg (add_nonneg err ηp) (Nat.cast_nonneg n)
  have pe := mul_nonneg err (Nat.cast_nonneg n)
  change |(a i:ℝ)-n/M|≤(e+d*(e+η))*n
  exact abs_le.mpr ⟨by nlinarith only [other,da,bounds.1,pn],
    by nlinarith only [upper i,big,pe]⟩

end
end TightJoints.Structural
