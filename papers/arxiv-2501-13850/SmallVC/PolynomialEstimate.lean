import SmallVC.PolynomialShadow
import SmallVC.PolynomialRemnant

namespace SmallVC.Polynomial
open Finset FinsetFamily
open scoped Classical
noncomputable section

/-- The two shadow regimes in §4.4. This discrete form uses colex interpolation
in place of the real parameter α in equations (5)–(9). -/
theorem deficit_estimate {d k m a b D H : ℕ} (hd : 4≤d) (big : d+1≤k)
    (E : Finset (Finset (Fin (k+2)))) (uni : Uniform E (d+1))
    (mfit : m≤(k+2).choose d) (mtotal : m≤(k+2).choose (d+1))
    (red : (k+2).choose (d+1)≤E.card+a+b*((k+2).choose d-m)+m)
    (faces : (∂ E).card≤D+H)
    (rows : D*(k+1-d)≤((k+2).choose (d+1)-m)*(d+1))
    (growth : 2*(k+1).choose (d-1)≤k.choose d) :
    (k+1).choose (d-1) ≤
      d*a+((d+1)+d*b)*((k+2).choose d-m)+H*(k+1-d) := by
  let t := (k+2).choose d-m
  let K := (k+1).choose (d-1)
  let C := (k+1).choose (d+1)
  let W := (k+1).choose d
  let q := k+1-d
  have split₁ : (k+2).choose d=W+K := by
    obtain ⟨d',rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d≠0)
    exact (Nat.choose_succ_succ (k+1) d').trans (Nat.add_comm ..)
  have split₂ : (k+2).choose (d+1)=C+W := (Nat.choose_succ_succ (k+1) d).trans (Nat.add_comm ..)
  have split₃ : C=k.choose (d+1)+k.choose d := (Nat.choose_succ_succ k d).trans (Nat.add_comm ..)
  have binomial : C*(d+1)=W*q := Nat.choose_succ_right_eq (k+1) d
  have sum : m+t=W+K := by dsimp [t]; rw [Nat.add_comm,Nat.sub_add_cancel mfit,split₁]
  let gap := (k+2).choose (d+1)-m
  have gapId : gap+m=C+W := by rw [←split₂]; exact Nat.sub_add_cancel mtotal
  have row : D*q≤gap*(d+1) := rows
  have missing : gap+K=C+t := by omega
  have count : C≤E.card+K+a+b*t := by change (k+2).choose (d+1)≤E.card+a+b*t+m at red; omega
  have rank : D*q + K*(d+1) ≤ W*q+t*(d+1) := by
    calc _ ≤ gap*(d+1)+K*(d+1) := Nat.add_le_add_right row _
         _ = _ := by rw [←Nat.add_mul,missing,Nat.add_mul,binomial]
  change K≤d*a+((d+1)+d*b)*t+H*q
  by_cases low : k.choose (d+1) ≤ E.card
  · have interpolation : W*q ≤ (D+H)*q+d*(K+a+b*t) := by
      by_cases upper : E.card≤C
      · have sl := shadow_slope big E uni low upper
        change (W-(∂ E).card)*q≤d*(C-E.card) at sl
        have loss : C-E.card≤K+a+b*t := by omega
        have z := sl.trans (Nat.mul_le_mul_left d loss)
        have base : W≤(∂ E).card+(W-(∂ E).card) := by omega
        calc _ ≤ ((∂ E).card+(W-(∂ E).card))*q := Nat.mul_le_mul_right _ base
             _ ≤ _ := by rw [Nat.add_mul]; exact Nat.add_le_add (Nat.mul_le_mul_right _ faces) z
      · have kk := integer_shadow_lower (r:=d+1) (m:=k+1)
            (by omega) (by omega) (by omega : k+1≤k+2) uni (by change C≤E.card; omega)
        have full : W≤(∂ E).card := by simpa [W] using kk
        exact (Nat.mul_le_mul_right _ (full.trans faces)).trans (Nat.le_add_right ..)
    rw [Nat.add_mul] at interpolation
    nlinarith only [rank,interpolation]
  · have cheap : K≤a+b*t := by change 2*K≤k.choose d at growth; omega
    calc K ≤ a+b*t := cheap
         _ ≤ d*(a+b*t) := Nat.le_mul_of_pos_left _ (by omega)
         _ ≤ _ := by nlinarith only [Nat.zero_le (t*(d+1)),Nat.zero_le (H*q)]

end
end SmallVC.Polynomial
