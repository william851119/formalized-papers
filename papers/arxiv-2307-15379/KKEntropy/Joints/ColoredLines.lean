import KKEntropy.Joints.ColoredBalance
import KKEntropy.Joints.ColoredVolume
import KKEntropy.Joints.VolumeLower

namespace KKEntropy.Joints
open Finset Real
open scoped Classical
noncomputable section

/-- The bound of Yu–Zhao's multijoints theorem, for the d selected colors.
Polynomials give the priority-polytope volume inequality. Balancing the
weighted sum of the d parameters, with one reciprocal color-family size per
line, bounds the product by AM–GM. -/
theorem colored_lines {K P : Type*} [Field K] [Fintype P] {d : ℕ} (hd : 2≤d)
    {L : Fin d → Type*} [∀ i,Fintype (L i)] (C : Configuration K P ((i : Fin d) × L i) d)
    (marked : ∀ p i,(C.pick p i).1=i) :
    (Fintype.card P:ℝ)^(d-1) ≤ d.factorial*∏ i,(Fintype.card (L i):ℝ) := by
  classical
  cases isEmpty_or_nonempty P with
  | inl empty =>
    have exp : d-1≠0 := by omega
    simp [Fintype.card_eq_zero,exp]
    positivity
  | inr inhabited =>
    let p := Classical.choice inhabited
    have sizePos (i : Fin d) : 0<(Fintype.card (L i):ℝ) := by
      haveI : Nonempty (L i) := ⟨(marked p i) ▸ (C.pick p i).2⟩
      exact Nat.cast_pos.mpr Fintype.card_pos
    let w (i : Fin d) := (Fintype.card (L i):ℝ)⁻¹
    let fee (l : (i : Fin d) × L i) := w l.1
    have nn (i : Fin d) : 0≤w i := inv_nonneg.mpr (sizePos i).le
    have pp : 0<(Fintype.card P:ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have dp : 0<(d:ℝ) := Nat.cast_pos.mpr (by omega)
    have fn : ∀ l,0≤fee l := fun l => nn l.1
    have sumFee : ∑ l,fee l=(d:ℝ) := by
      rw [Fintype.sum_sigma]
      change (∑ i, ∑ _ : L i,w i)=_
      calc
        _ = ∑ _ : Fin d,(1:ℝ) := sum_congr rfl (fun i _ => by
          rw [sum_const,card_univ,nsmul_eq_mul]; exact mul_inv_cancel₀ (sizePos i).ne')
        _ = _ := by simp
    obtain ⟨S,ne,critical,ratio⟩ := C.exists_criticalCost fee fn
    haveI : Nonempty ↥S := by obtain ⟨p,hp⟩ := ne; exact ⟨⟨p,hp⟩⟩
    let C' := C.induced S
    let f (l : C.linesOn S) := fee l.val
    have pick (q : S) (i : Fin d) : f (C'.pick q i)=w i := by
      change w (C.pick q.val i).1=w i
      rw [marked]
    have rows (q : S) : ∑ i,f (C'.pick q i)=∑ i,w i := by simp only [pick]
    obtain ⟨z,hz,balanced⟩ := C'.exists_balanced_cost f (fun l => fn l.val) rows critical (C.induced_uses_lines S)
    let t := (∑ l∈C.linesOn S, fee l)/(S.card:ℝ)
    have tn : 0≤t := div_nonneg (sum_nonneg fun l _ => fn l) (Nat.cast_nonneg _)
    have row' (q : S) : ∑ i,w i*C'.beta z q i=t := by
      have h := balanced q
      simpa only [f,pick,Fintype.card_coe,sum_coe_sort,t] using h
    have ratio' : t/d≤1/(Fintype.card P:ℝ) := by
      rw [sumFee] at ratio
      apply (div_le_iff₀ dp).mpr
      exact ratio.trans_eq (by ring)
    have bounds (q : S) : (∏ i,w i)*polyVolume (C'.beta z q) 1 ≤ (1/(Fintype.card P:ℝ))^d :=
      (polyVolume_weighted_box (by omega) w _ nn tn (row' q)).trans
        (pow_le_pow_left₀ (div_nonneg tn dp.le) ratio' _)
    have lower := C'.volume_sum_lower z hz
    have small : (S.card:ℝ)≤Fintype.card P := Nat.cast_le.mpr (card_le_univ _)
    have result : (∏ i,w i)/(d.factorial:ℝ) ≤ (Fintype.card P:ℝ)*(1/(Fintype.card P:ℝ))^d := calc
      _ ≤ (∏ i,w i)*∑ q,polyVolume (C'.beta z q) 1 := by
        rw [←mul_one_div]; exact mul_le_mul_of_nonneg_left lower (prod_nonneg fun i _ => nn i)
      _ = ∑ q,(∏ i,w i)*polyVolume (C'.beta z q) 1 := mul_sum ..
      _ ≤ ∑ _q : S,(1/(Fintype.card P:ℝ))^d := sum_le_sum (fun q _ => bounds q)
      _ ≤ _ := by simp only [sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul]; gcongr
    have fac : (0:ℝ)<d.factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
    have prod : 0<∏ i,(Fintype.card (L i):ℝ) := prod_pos (fun i _ => sizePos i)
    simp only [w,prod_inv_distrib,one_div_pow] at result
    field_simp [fac.ne',prod.ne',pp.ne'] at result
    apply le_of_mul_le_mul_right (a:=(Fintype.card P:ℝ)) _ pp
    rw [←pow_succ,show d-1+1=d by omega]
    simpa only [mul_assoc,mul_left_comm,mul_comm] using result

end
end KKEntropy.Joints
