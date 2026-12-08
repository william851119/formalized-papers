import ColorfulKK.CliqueEntropy
import ColorfulKK.EdgeCounts
import Mathlib.Data.Nat.Factorial.BigOperators

namespace ColorfulKK.Clique
open CliquePowers CliquePowers.Entropy Finset Real
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {r d : ℕ} (G : Graph V r)

private theorem twice_pairs (r : ℕ) : 2 * (r+1).choose 2 = r*(r+1) := by
  have h := (Nat.descFactorial_eq_factorial_mul_choose (r+1) 2).symm
  simpa [Nat.descFactorial, Nat.factorial] using h

private theorem tail_product (hd : 2 ≤ d) :
    (∏ s ∈ range (d-2), (r-1-s)) * (2 * (r+1).choose 2) = d.factorial * (r+1).choose d := by
  have h := Nat.descFactorial_mul_descFactorial (n:=r+1) hd
  rw [Nat.descFactorial_eq_prod_range,show r+1-2=r-1 by omega,
    Nat.descFactorial_eq_factorial_mul_choose,Nat.descFactorial_eq_factorial_mul_choose] at h
  simpa [Nat.factorial] using h

private theorem count_of_log {m x : ℝ} (hm : 0 < m) (hx : 0 < x) (hd : 4 ≤ d) (hr : d ≤ r+1)
    (h : 2 * log (d.factorial * x) ≤ d * log (2*m) +
      log ((∏ s ∈ range (d-2), ((r-1-s : ℕ) : ℝ)^2) / ((r : ℝ)*(r+1))^(d-2))) :
    x ≤ (r+1).choose d * (m / (r+1).choose 2) ^ ((d : ℝ) / 2) := by
  let C : ℝ := (r+1).choose 2
  let B : ℝ := (r+1).choose d
  let T : ℝ := ∏ s ∈ range (d-2), ((r-1-s : ℕ) : ℝ)
  have cp : 0 < C := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have bp : 0 < B := Nat.cast_pos.mpr (Nat.choose_pos hr)
  have fp : 0 < (d.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos d)
  have tp : 0 < T := by
    apply prod_pos
    intro s hs
    have := mem_range.mp hs
    exact_mod_cast (by omega : 0 < r - 1 - s)
  have eq1 : 2*C = (r:ℝ)*(r+1) := by dsimp [C]; exact_mod_cast twice_pairs r
  have eq2 : T * (2*C) = d.factorial * B := by
    dsimp [T,C,B]
    exact_mod_cast tail_product (r:=r) (by omega : 2 ≤ d)
  have two : (0:ℝ) < 2 := by norm_num
  have logeq := congrArg log eq2
  rw [log_mul tp.ne' (mul_pos two cp).ne',log_mul two.ne' cp.ne',log_mul fp.ne' bp.ne'] at logeq
  rw [prod_pow,←eq1,log_div (pow_pos tp 2).ne' (pow_pos (mul_pos two cp) _).ne',
    log_pow,log_pow,log_mul two.ne' cp.ne',log_mul fp.ne' hx.ne',log_mul two.ne' hm.ne',
    Nat.cast_sub (by omega : 2 ≤ d)] at h
  change x ≤ B * (m/C)^((d:ℝ)/2)
  apply (log_le_log_iff hx (mul_pos bp (rpow_pos_of_pos (div_pos hm cp) _))).mp
  rw [log_mul bp.ne' (rpow_pos_of_pos (div_pos hm cp) _).ne',log_rpow (div_pos hm cp),
    log_div hm.ne' cp.ne']
  change 2 * (log (d.factorial : ℝ) + log x) ≤
    d * (log 2 + log m) + ((2 : ℕ) * log T - ((d : ℝ) - 2) * (log 2 + log C)) at h
  norm_num only [Nat.cast_ofNat] at h
  nlinarith

/-- Theorem 1.8. The exponent is the real number d/2, including odd d. -/
theorem theorem1_8 (hd : 4 ≤ d) (hr : d ≤ r+1) :
    ((G.cliques d).card : ℝ) ≤ (r+1).choose d *
      (((G.cliques 2).card : ℝ) / (r+1).choose 2) ^ ((d : ℝ) / 2) := by
  by_cases positive : 0 < (G.cliques d).card
  · have ne := Ordered.inhabited (card_pos.mp positive) (G.cliques_uniform d)
    let P := Ordered.law ne
    let i : Fin d := ⟨0,by omega⟩
    let j : Fin d := ⟨1,by omega⟩
    have ij : i ≠ j := by intro e; have := congrArg Fin.val e; simp [i,j] at this
    have mpos := card_pos.mpr ⟨_,G.sample_pair_edge i j ij (Classical.choice ne)⟩
    have h := theorem5_1 G (G.uniform_symmetric ne) hd hr ij
    rw [G.uniform_entropy ne] at h
    apply count_of_log (Nat.cast_pos.mpr mpos) (Nat.cast_pos.mpr positive) hd hr
    exact h.trans (add_le_add (mul_le_mul_of_nonneg_left (G.pair_entropy_bound P i j ij)
      (Nat.cast_nonneg _)) le_rfl)
  · rw [show (G.cliques d).card = 0 by omega,Nat.cast_zero]
    positivity

end
end ColorfulKK.Clique
