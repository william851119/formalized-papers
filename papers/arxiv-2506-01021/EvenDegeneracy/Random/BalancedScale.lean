import EvenDegeneracy.Random.UnbalancedTheorem

namespace EvenDegeneracy.Random.Bipartite
open Finset Real Filter
open scoped Classical Topology
noncomputable section

def blockWidth (N k : ℕ) (i : Fin k) := N/k + if i.val<N%k then 1 else 0

theorem sum_widths (N k : ℕ) (pos : 0<k) : (∑i,blockWidth N k i)=N := by
  let cut : Fin k := ⟨N%k,Nat.mod_lt N pos⟩
  have eq : (univ.filter (fun i : Fin k=>i.val<N%k))=Iio cut := by ext; simp [cut,Fin.lt_def]
  simp only [blockWidth,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,sum_boole,eq,Fin.card_Iio]
  exact Nat.div_add_mod N k

/-- The balanced widths, their total, and the error budget in the proof of Lemma 3.16. -/
theorem scale_3_16 {s : ℝ} (sp : 0<s) (sh : s≤1/2) :
    ∃ k : ℕ, k=⌊6/s⌋₊ ∧ 0<k ∧ ∀ᶠ η : ℕ in atTop, ∀ N n : ℕ, η≤N → N≤n →
      (∀i : Fin k, 5*(blockWidth N k i:ℝ)/s≤n ∧ (η:ℝ)*s/10≤(blockWidth N k i:ℝ)) ∧
      (k:ℝ)*exp (-(η:ℝ)*s^2/20)≤exp (-(η:ℝ)*s^2/30) ∧ exp (-(η:ℝ)*s^2/30)<1 := by
  let k := ⌊6/s⌋₊
  have kl : (k:ℝ)*s≤6 := (le_div_iff₀ sp).mp (Nat.floor_le (by positivity))
  have ku : 6<((k:ℝ)+1)*s := (div_lt_iff₀ sp).mp (Nat.lt_floor_add_one _)
  have kp : 0<k := by by_contra! z; have := Nat.eq_zero_of_le_zero z; rw [this] at ku; norm_num at ku; linarith
  have kpos : 0<(k:ℝ) := by exact_mod_cast kp
  refine ⟨k,rfl,kp,?_⟩
  have tend : Tendsto (fun η : ℕ=>(η:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [tend.eventually_ge_atTop (10*k),tend.eventually_ge_atTop (60*k/s^2)] with η ηk ηs N n hN hn
  have hη : 0<(η:ℝ) := by linarith
  have hN' : (η:ℝ)≤N := by exact_mod_cast hN
  have hn' : (N:ℝ)≤n := by exact_mod_cast hn
  have sk : 11/2≤(k:ℝ)*s := by linarith
  constructor
  · intro i
    have floor : k*(N/k)≤N := Nat.mul_div_le N k
    have ceil : N≤k*(N/k)+k := by have := Nat.div_add_mod N k; have := Nat.mod_lt N kp; omega
    have lo : N ≤ k*blockWidth N k i+k := by
      apply le_trans ceil
      have h : N/k≤blockWidth N k i := Nat.le_add_right ..
      exact Nat.add_le_add_right (Nat.mul_le_mul_left k h) _
    have hi : k*blockWidth N k i≤N+k := by
      have h : blockWidth N k i≤N/k+1 := by unfold blockWidth; split <;> omega
      calc
        _ ≤ k*(N/k+1) := Nat.mul_le_mul_left k h
        _ ≤ _ := by rw [Nat.mul_add,Nat.mul_one]; omega
    have lo' : (N:ℝ)≤k*(blockWidth N k i:ℝ)+k := by exact_mod_cast lo
    have hi' : (k:ℝ)*(blockWidth N k i:ℝ)≤N+k := by exact_mod_cast hi
    constructor
    · apply (div_le_iff₀ sp).mpr
      apply le_of_mul_le_mul_left _ kpos
      nlinarith [mul_le_mul_of_nonneg_right sk (show 0≤(n:ℝ) by positivity)]
    · apply le_of_mul_le_mul_left _ kpos
      nlinarith [mul_le_mul_of_nonneg_right kl hη.le]
  · constructor
    · have threshold := (div_le_iff₀ (sq_pos_of_pos sp)).mp ηs
      calc
        _ ≤ exp (η*s^2/60)*exp (-(η:ℝ)*s^2/20) := mul_le_mul_of_nonneg_right
          (by linarith [add_one_le_exp ((η:ℝ)*s^2/60)]) (exp_pos _).le
        _ = _ := by rw [←exp_add]; congr 1; ring
    · apply exp_lt_one_iff.mpr
      have := mul_pos hη (sq_pos_of_pos sp)
      linarith

end
end EvenDegeneracy.Random.Bipartite
