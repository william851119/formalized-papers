import AlmostNets.Gram
import AlmostNets.Perturbed

namespace AlmostNets
open Matrix Finset
open scoped Classical
noncomputable section

/-- Lemma 4, with explicit absolute constant and the weaker level assumption 2k≤n. -/
theorem lemma_four {q d n k : ℕ} {m ε : ℝ} {P : Finset (Point d)}
    (net : IsAlmostNet q n m ε P) (hq : 2≤q) (hm : 0<m) (he : 0<ε) (small : ε<1/4)
    (hk : 1≤k) (hd : 2*k≤d) (hn : 2*k≤n)
    (large : 1≤(d.choose k : ℝ)*(2*ε)^2) :
    (Real.log 2/512)*Real.log (d.choose k) ≤ m*((q:ℝ)^(2*k)*ε^2*Real.log (1/ε)) := by
  classical
  letI : NeZero q := ⟨by omega⟩
  let B : BasicBox q d := prefixBox (by omega) ⟨0,by omega⟩ (n-2*k)
  have level : B.level+2*k=n := by rw [prefixBox_level,Nat.sub_add_cancel hn]
  let U := characterMatrix k B P
  let t : ℕ := B.count P
  have gramBound := claim_six net hq hm he.le (by linarith) hd B level
  have l := perturbed_factor ((t:ℂ)⁻¹ • U) Uᴴ (2*ε) (by positivity) (by linarith)
    (by simpa [row_card] using large) (gram_hermitian k B P) gramBound.1 gramBound.2
  change _ ≤ (Fintype.card (B.sample P) : ℝ) at l
  rw [row_card,Fintype.card_coe] at l
  change _ ≤ (t:ℝ) at l
  obtain ⟨I,_,ci⟩ := Finset.exists_subset_card_eq
    (s:=(Finset.univ : Finset (Fin d))) (by simpa using hd)
  have upper := (box_count_bounds net (by omega) B I (by rwa [ci])).2
  rw [ci] at upper
  change (t:ℝ) ≤ _ at upper
  let δ := 2*ε
  let Y := (δ^2)⁻¹
  have dp : 0<δ := by dsimp [δ]; positivity
  have ds : δ<1/2 := by dsimp [δ]; linarith
  have yp : 1<Y := by
    dsimp [Y]
    rw [inv_eq_one_div,lt_div_iff₀ (sq_pos_of_pos dp)]
    nlinarith [mul_nonneg dp.le (sub_nonneg.mpr ds.le)]
  have yl := Real.log_pos yp
  have el : 0<Real.log (1/ε) := Real.log_pos ((lt_div_iff₀ he).mpr (by linarith))
  have yupper : Real.log Y ≤ 2*Real.log (1/ε) := by
    dsimp [Y,δ]
    rw [Real.log_inv,Real.log_pow,Real.log_mul (by norm_num) he.ne',one_div,Real.log_inv]
    norm_num only [Nat.cast_ofNat]
    linarith [Real.log_pos (by norm_num : (1:ℝ)<2)]
  change (Real.log 2/32)*(Y*Real.log (d.choose k)/Real.log Y)≤(t:ℝ) at l
  have lc : (Real.log 2/32)*Y*Real.log (d.choose k) ≤ (t:ℝ)*Real.log Y := by
    apply (div_le_iff₀ yl).mp
    simpa only [mul_div_assoc,mul_assoc] using l
  have c := mul_le_mul_of_nonneg_right lc (sq_nonneg δ)
  have cancel : Y*δ^2=1 := inv_mul_cancel₀ (sq_pos_of_pos dp).ne'
  have A : (Real.log 2/32)*Real.log (d.choose k) ≤ (t:ℝ)*Real.log Y*δ^2 := by
    calc
      _ = ((Real.log 2/32)*Y*Real.log (d.choose k))*δ^2 := by
        conv_lhs => rw [← mul_one ((Real.log 2/32)*Real.log (d.choose k)),← cancel]
        ring
      _ ≤ _ := c
  have YU := mul_le_mul_of_nonneg_left yupper (show 0≤(t:ℝ)*δ^2 by positivity)
  have tu : (t:ℝ) ≤ 2*(q:ℝ)^(2*k)*m := by
    nlinarith only [upper,mul_le_mul_of_nonneg_right (show 1+ε≤2 by linarith)
      (show 0≤(q:ℝ)^(2*k)*m by positivity)]
  have tf := mul_le_mul_of_nonneg_right tu (show 0≤ε^2*Real.log (1/ε) by positivity)
  dsimp [δ] at A YU
  nlinarith only [A,YU,tf]

end
end AlmostNets
