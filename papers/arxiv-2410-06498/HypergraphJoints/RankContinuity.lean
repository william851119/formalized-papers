import HypergraphJoints.RankLipschitz
import KKEntropy.FlatCountsBalance

namespace HypergraphJoints.Pattern.Configuration
open Finset Filter
open KKEntropy.Questions.FlatCounts.Balance (lower)
open scoped Classical
noncomputable section
variable {d r : ℕ} {K P : Type*} [Field K] [Fintype P] {H : Pattern d r}
    {L : Fin r→Type*} (C : Configuration K H P L)

private theorem layer_ratio (k n : ℕ) :
    (((n+1+k).choose k-(n+k).choose k:ℕ):ℝ)/((n+1+k).choose k:ℝ)=
      (k:ℝ)/((n:ℝ)+1+k) := by
  have mono : (n+k).choose k≤(n+1+k).choose k :=
    Nat.choose_le_choose _ (by omega)
  have h := Nat.choose_mul_succ_eq (n+k) k
  rw [show n+k+1=n+1+k by omega,show n+1+k-k=n+1 by omega] at h
  have hr := congrArg (fun t : ℕ=>(t:ℝ)) h
  simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_one] at hr
  have pos : (0:ℝ)<(n+1+k).choose k := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  rw [Nat.cast_sub mono,div_eq_div_iff pos.ne' (by positivity)]
  linarith only [hr]

theorem fraction_change (tag : P→ℕ) (ε : ℝ) (ep : 0<ε) :
    ∀ᶠ n : ℕ in atTop,∀ (a : P→ℤ) (S : Finset P) (p : P) (i : Fin r) (l : L i),
      |(C.rankCount tag (lower a S 1) (n+1) p i l:ℝ)/((n+1+H.dim i).choose (H.dim i):ℝ)-
        (C.rankCount tag a (n+1) p i l:ℝ)/((n+1+H.dim i).choose (H.dim i):ℝ)|<ε := by
  classical
  obtain ⟨M,hM⟩ := exists_nat_gt ((Fintype.card P:ℝ)*d/ε)
  filter_upwards [eventually_ge_atTop M] with n hn a S p i l
  by_cases hit : p∈C.sites i l
  · let q : C.sites i l := ⟨p,hit⟩
    let b := lower a S 1
    let k := H.dim i
    let D := (n+1+k).choose k-(n+k).choose k
    let F := (n+1+k).choose k
    have one (x : C.sites i l) : |(b x.val-b p)-(a x.val-a p)|≤1 := by
      simp only [b,lower]
      split_ifs <;> apply abs_le.mpr <;> constructor <;> omega
    have sumBound := sum_le_sum (s:=univ) (fun x _=>one x)
    simp only [sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul,mul_one] at sumBound
    have grow := C.lemma4_4 tag a b n i l q
    change |(C.rankCount tag b (n+1) p i l:ℤ)-C.rankCount tag a (n+1) p i l|≤
      (∑x : C.sites i l,|(b x.val-b p)-(a x.val-a p)|)*(D:ℤ) at grow
    have countSites : ((C.sites i l).card:ℤ)≤Fintype.card P := by exact_mod_cast card_le_univ _
    have diff := grow.trans (mul_le_mul_of_nonneg_right (sumBound.trans countSites) (Int.natCast_nonneg D))
    have realDiff : |(C.rankCount tag b (n+1) p i l:ℝ)-C.rankCount tag a (n+1) p i l|≤
        (Fintype.card P:ℝ)*D := by exact_mod_cast diff
    have fp : (0:ℝ)<F := Nat.cast_pos.mpr (Nat.choose_pos (show k≤n+1+k by omega))
    rw [←sub_div,abs_div,abs_of_pos fp]
    refine (div_le_div_of_nonneg_right realDiff fp.le).trans_lt ?_
    rw [mul_div_assoc,show (D:ℝ)/F=_ from layer_ratio k n,←mul_div_assoc,div_lt_iff₀ (by positivity)]
    have bound := (div_lt_iff₀ ep).mp hM
    have kn : (k:ℝ)≤d := Nat.cast_le.mpr (H.dim_lt i).le
    have nn : (M:ℝ)≤n := Nat.cast_le.mpr hn
    nlinarith only [bound, mul_le_mul_of_nonneg_left kn (Nat.cast_nonneg (α:=ℝ) (Fintype.card P)),
      mul_le_mul_of_nonneg_right nn ep.le,mul_nonneg ep.le (Nat.cast_nonneg (α:=ℝ) k),ep]
  · simpa only [rankCount,dif_neg hit,Nat.cast_zero,zero_div,sub_self,abs_zero] using ep

end
end HypergraphJoints.Pattern.Configuration
