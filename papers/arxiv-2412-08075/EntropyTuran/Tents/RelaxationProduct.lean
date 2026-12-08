import EntropyTuran.Tents.RelaxationMean

namespace EntropyTuran.Tents
open Finset
open scoped BigOperators

/-- The product estimate used to finish Theorem 8.3. The last normalized
term is 1/r, so Claim 8.6 bounds the full normalized arithmetic mean. -/
theorem relaxation_product {k r s : ℕ} (hs : 0 < s) (sk : s < k) (kr : k ≤ r)
    (cond : (∑ j∈range (s-1), ((j+1:ℕ):ℝ)/((r:ℝ)-(j+1:ℕ))) ≤ (k-s:ℕ))
    (x : ℕ → ℝ) (last : x k=1) (nn : ∀ i, 0 ≤ x i)
    (gaps : ∀ i j : ℕ, 1 ≤ i → i ≤ k-s → i ≤ j → j < k →
      x i/((r-k+i:ℕ):ℝ) ≤ x (j+1)-x j) :
    (∏ j∈range k,x (j+1)) ≤ (r.descFactorial k:ℝ)/(r:ℝ)^k := by
  have kp : (0:ℝ)<k := Nat.cast_pos.mpr (by omega)
  have rp : (0:ℝ)<r := Nat.cast_pos.mpr (by omega)
  let d (j : ℕ) : ℝ := ((r-k:ℕ):ℝ)+(j+1:ℕ)
  have dp (j : ℕ) : 0<d j := by dsimp [d]; positivity
  have sum := claim8_6 hs sk kr cond x gaps
  have top : k-1+1=k := by omega
  have dk : d (k-1)=r := by
    dsimp only [d]
    rw [top,Nat.cast_sub kr]
    ring
  have upper : (∑ j∈range k,x (j+1)/d j) ≤ k*(1/(r:ℝ)) := by
    rw [show range k=range ((k-1)+1) by rw [top],sum_range_succ,top,last,dk]
    simp only [Nat.cast_add] at sum
    rw [last,Nat.cast_sub (show 1≤k by omega),Nat.cast_one] at sum
    change (∑ j∈range (k-1), x (j+1)/(((r-k:ℕ):ℝ)+(j+1:ℕ))) + _ ≤ _
    simp only [Nat.cast_add,Nat.cast_one] at sum ⊢
    linarith
  have am := lemma8_5 k (z:=((r-k:ℕ):ℝ)) (Nat.cast_nonneg _) x nn
  have av : (∑ j∈range k,x (j+1)/d j)/k ≤ 1/(r:ℝ) :=
    (div_le_iff₀ kp).mpr (by linarith)
  have pp : 0 ≤ ∏ j∈range k,d j := prod_nonneg (fun j _ => (dp j).le)
  have bound := mul_le_mul_of_nonneg_right (pow_le_pow_left₀
    (div_nonneg (sum_nonneg (fun j _ => div_nonneg (nn _) (dp j).le)) kp.le) av k) pp
  have factors : (∏ j∈range k,d j) = (r.descFactorial k:ℝ) := by
    rw [Nat.descFactorial_eq_prod_range,Nat.cast_prod,←prod_range_reflect (fun j => ((r-j:ℕ):ℝ)) k]
    apply prod_congr rfl
    intro j hj
    have lt := mem_range.mp hj
    change ((r-k:ℕ):ℝ)+(j+1:ℕ) = _
    exact_mod_cast (show r-k+(j+1)=r-(k-1-j) by omega)
  exact (am.trans bound).trans_eq (by rw [factors,div_pow,one_pow]; ring)

end EntropyTuran.Tents
