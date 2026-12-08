import ColorfulKK.TriangleEntropy
import ColorfulKK.EntropyStability

namespace ColorfulKK.Triangle
open CliquePowers.Entropy Real Finset
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ} (G : Graph V r) (P : Law (Ω G))

def slack := 3*nats (push P (G.pair 0 1))+log (((r:ℝ)-2)/r)-2*nats P

theorem full_gain (sym : G.Symmetric P) : nats (fullMix G P)-nats P=
    h3 G P+log (1+exp (-colorInfo G P 1)+exp (-colorInfo G P 0)) := by
  have eq := congrArg log (full_mix_power G P sym)
  rw [log_mul (exp_pos _).ne' (by positivity),log_exp,log_exp] at eq
  simpa only [exp_neg,one_div] using eq

theorem tail_gain (sym : G.Symmetric P) : nats (tailMix G P)-nats P=
    h3 G P+log (1+exp (-colorInfo G P 1)) := by
  have eq := congrArg log (tail_mix_power G P sym)
  rw [log_mul (exp_pos _).ne' (by positivity),log_exp,log_exp] at eq
  simpa only [exp_neg,one_div] using eq

def profile (hr : 3≤r) (sym : G.Symmetric P) : Structure.Profile ((r:ℝ)-2) where
  h1 := h1 G P
  h2 := h2 G P
  h3 := h3 G P
  u := colorInfo G P 1
  v := colorInfo G P 0
  one_upper := by
    rw [show (r:ℝ)-2+1=r-1 by ring]
    simpa only [Nat.cast_sub (show 1≤r by omega),Nat.cast_one] using colorInfo_one G P
  pair_upper := by
    rw [show (r:ℝ)-2+1=r-1 by ring,mul_comm]
    simpa only [Nat.cast_mul,Nat.cast_sub (show 1≤r by omega),Nat.cast_sub (show 2≤r by omega),Nat.cast_one,
      Nat.cast_ofNat] using colorInfo_two G P
  claim43 := by rw [show (r:ℝ)-2+1=r-1 by ring]; exact claim4_3 G P hr sym
  claim44 := by rw [show (r:ℝ)-2+1=r-1 by ring,sub_add_cancel]; exact claim4_4 G P hr sym
  mixture_bound := by rw [←full_gain G P sym]; exact full_mix_bound G P sym

theorem profile_slack (hr : 3≤r) (sym : G.Symmetric P) : (profile G P hr sym).deficit=slack G P := by
  change h1 G P+h2 G P+log (((r:ℝ)-2)/((r:ℝ)-2+2))-2*h3 G P=_
  rw [sub_add_cancel]
  have pair : h1 G P+h2 G P=nats (push P (G.pair 0 1)) := by
    change _+(nats (push P (G.pair 0 1))-nats (push P (G.vertex 0)))=_
    unfold h1; ring
  unfold slack; linarith [full_entropy G P]

theorem normalized_weight (sym : G.Symmetric P) (i : Fin 3) :
    (fullWeights G P).mass i=exp (-colorInfo G P i)/(1+exp (-colorInfo G P 1)+exp (-colorInfo G P 0)) := by
  rw [full_weights,Fin.sum_univ_three]
  have form (j : Fin 3) : exp (nats (extension G P j))=
      exp (nats P+h3 G P)*exp (-colorInfo G P j) := by rw [extension_entropy G sym,sub_eq_add_neg,exp_add]
  simp only [form,colorInfo_zero,neg_zero,exp_zero,mul_one]
  rw [show exp (nats P+h3 G P)*exp (-colorInfo G P 0)+exp (nats P+h3 G P)*exp (-colorInfo G P 1)+
      exp (nats P+h3 G P)=exp (nats P+h3 G P)*(1+exp (-colorInfo G P 1)+exp (-colorInfo G P 0)) by ring]
  exact mul_div_mul_left _ _ (exp_pos _).ne'

/-- The mixture entropy lower bounds in Lemma 6.5(a,b). -/
theorem lemma6_5ab (hr : 3≤r) (sym : G.Symmetric P) :
    h1 G P-slack G P≤nats (fullMix G P)-nats P ∧
    h2 G P-slack G P≤nats (tailMix G P)-nats P := by
  have q : 1≤(r:ℝ)-2 := by exact_mod_cast (show 1≤((r:ℤ)-2) by omega)
  rw [full_gain G P sym,tail_gain G P sym,←profile_slack G P hr sym]
  exact (profile G P hr sym).mixtures q

theorem lemma6_5c (hr : 3≤r) (sym : G.Symmetric P) (small : slack G P≤1/2) :
    |(fullWeights G P).mass 0-1/((r:ℝ)-1)^2|≤4*slack G P ∧
    |(fullWeights G P).mass 1-((r:ℝ)-2)/((r:ℝ)-1)^2|≤4*slack G P ∧
    |(fullWeights G P).mass 2-((r:ℝ)-2)/((r:ℝ)-1)|≤4*slack G P := by
  have q : 1≤(r:ℝ)-2 := by exact_mod_cast (show 1≤((r:ℤ)-2) by omega)
  let D := profile G P hr sym
  have e : D.deficit=slack G P := profile_slack ..
  have bound := (D.weights q).probability_bounds q (D.nonnegative q) (e ▸ small)
  rw [←e]
  simp only [normalized_weight G P sym,colorInfo_zero,neg_zero,exp_zero]
  simpa only [Structure.Weights.total,Structure.Profile.weights,D,profile,
    show (r:ℝ)-2+1=r-1 by ring] using bound

end
end ColorfulKK.Triangle
