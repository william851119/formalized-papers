import TightJoints.Structural.TransverseRoots

namespace TightJoints.Structural
open KKEntropy.Joints Kakeya MvPolynomial Finset
open scoped Classical
noncomputable section
variable {K P L : Type*} [Field K] [Fintype P] [Fintype L] {d : ℕ}
    {C : Configuration K P L d}

/-- Explicit choices for the O(ε) constants in the comparison of coordinates.
The quantities are errors per unit of n. -/
structure Precision (d : ℕ) (M : ℝ) where
  ε : ℝ
  level : ℝ
  localError : ℝ
  remoteUpper : ℝ
  remoteError : ℝ
  positive : 0<ε
  small : ε<1
  level_eq : level=ε*d/M
  local_eq : localError=level+d*(level+d*(M-d+1)/(M*(M-d))*ε)
  remote_eq : remoteUpper=d*(M-d+1)/(M*(M-d))*ε+(M-d)*(level+((d:ℝ)-1)*localError)
  total_eq : remoteError=d*(localError+remoteUpper)
  local_nonneg : 0≤localError
  upper_nonneg : 0≤remoteUpper
  remote_nonneg : 0≤remoteError
  covers : localError≤remoteError
  slack : ((d:ℝ)-1)*(localError+remoteError)<1/M-remoteError

theorem exists_precision (hd : 0<d) {M : ℝ} (nontrivial : (d:ℝ)<M) :
    Nonempty (Precision d M) := by
  have dp : 0<(d:ℝ) := Nat.cast_pos.mpr hd
  have d1 : 1≤(d:ℝ) := by exact_mod_cast hd
  have Mp := dp.trans nontrivial
  have gap := sub_pos.mpr nontrivial
  let s := (d:ℝ)/M
  let l := d*(M-d+1)/(M*(M-d))
  let a := s+d*(s+l)
  let b := l+(M-d)*(s+((d:ℝ)-1)*a)
  let c := (d:ℝ)*(a+b)
  let w := ((d:ℝ)-1)*(a+c)+c
  have sp : 0<s := div_pos dp Mp
  have lp : 0<l := div_pos (mul_pos dp (by linarith)) (mul_pos Mp gap)
  have ap : 0<a := add_pos sp (mul_pos dp (add_pos sp lp))
  have bp : 0<b := add_pos lp (mul_pos gap (add_pos_of_pos_of_nonneg sp (mul_nonneg (sub_nonneg.mpr d1) ap.le)))
  have cp : 0<c := mul_pos dp (add_pos ap bp)
  have wp : 0<w := add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr d1) (add_pos ap cp).le) cp
  let ε := min (1/2:ℝ) ((1/M)/(w+1))
  have ep : 0<ε := lt_min (by norm_num) (div_pos (one_div_pos.mpr Mp) (by linarith))
  have e1 : ε<1 := (min_le_left ..).trans_lt (by norm_num)
  have ew : ε*(w+1)≤1/M := (le_div_iff₀ (by linarith : 0<w+1)).mp (min_le_right ..)
  refine ⟨⟨ε,s*ε,a*ε,b*ε,c*ε,ep,e1,by dsimp [s]; ring,
    by dsimp [a,l]; ring,by dsimp [b,l]; ring,by dsimp [c]; ring,
    (mul_pos ap ep).le,(mul_pos bp ep).le,(mul_pos cp ep).le,?_,?_⟩⟩
  · exact mul_le_mul_of_nonneg_right ((le_add_of_nonneg_right bp.le).trans
      (le_mul_of_one_le_left (add_pos ap bp).le d1)) ep.le
  · dsimp only [w] at ew
    nlinarith only [ew,ep]

theorem Precision.level_close {M : ℝ} (pr : Precision d M) {n : ℕ} {a : Exponent d}
    (lo : ((1-pr.ε)*d/M)*n≤a.degree) (hi : (a.degree:ℝ)≤(d:ℝ)*n/M) :
    |(a.degree:ℝ)-d*n/M|≤pr.level*n := by
  rw [pr.level_eq]
  have eq : ((1-pr.ε)*d/M)*n=(d:ℝ)*n/M-pr.ε*d/M*n := by ring
  rw [eq] at lo
  have pos : 0≤pr.ε*d/M*n := by linarith
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem Precision.local_close {M : ℝ} (pr : Precision d M) (tight : Tight C M) (hd : 0<d)
    (nontrivial : (d:ℝ)<M) {n : ℕ} {q : P} {a : Exponent d} {f : Poly (Fin d) K}
    (deg : f.totalDegree≤n) (jets : ∀v,Vanishes ⌈((1-pr.ε)*d/M)*n⌉₊ (C.point v) f)
    (nz : C.jet q a f≠0) (lo : ((1-pr.ε)*d/M)*n≤a.degree) (hi : (a.degree:ℝ)≤(d:ℝ)*n/M)
    (i : Fin d) : |(a i:ℝ)-n/M|≤pr.localError*n := by
  have lp : 0≤pr.level := by
    rw [pr.level_eq]
    exact div_nonneg (mul_nonneg pr.positive.le (Nat.cast_nonneg _))
      ((Nat.cast_pos.mpr hd).trans nontrivial).le
  rw [pr.local_eq]
  exact lemma4_6 tight hd nontrivial pr.positive.le lp deg jets nz (pr.level_close lo hi) i

end
end TightJoints.Structural
