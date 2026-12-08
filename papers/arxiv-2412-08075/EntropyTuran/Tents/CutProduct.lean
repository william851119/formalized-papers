import EntropyTuran.Tents.CutRuns

namespace EntropyTuran.Tents
open CliquePowers CliquePowers.Entropy Finset Real
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {c i N : ℕ} {G : Finset (Finset V)}

/-- Dividing (7.1) by the exponential of the common bound (7.3) leaves
exactly the product of ratios raised to the positive cutoff gaps. -/
theorem cut_product (P : Law (Ordered G (c+i+1))) (δ : ℕ → ℕ) (pos : ∀ j,0 < δ j)
    (room : start δ i < N) :
    exp (cutEntropy P (cutsOf δ pos room) -
      (faceEntropy P c + (N:ℝ)*increment P (c+1))) =
      ∏ j ∈ range i,(ratio P (j+1)/ratio P (i+1))^(δ j) := by
  let T := cutsOf δ pos room
  let f (m : ℕ) := increment P (c+(T.filter (fun j => m < j.val)).card+1)-increment P (c+1)
  let g (j : ℕ) := log (ratio P (j+1)/ratio P (i+1))
  have quotient (j : ℕ) (hj : j ≤ i) : g j =
      increment P (c+(i-j)+1)-increment P (c+1) := by
    dsimp only [g]
    rw [log_div (ratio_positive P (j+1)).ne' (ratio_positive P (i+1)).ne']
    simp only [ratio,log_exp]
    rw [show c+i+1+1-(j+1) = c+(i-j)+1 by omega,show c+i+1+1-(i+1)=c+1 by omega]
    ring
  have zero : g i = 0 := by simp [g]
  have total : cutEntropy P T - (faceEntropy P c + (N:ℝ)*increment P (c+1)) =
      ∑ m ∈ range N,f m := by
    rw [←Fin.sum_univ_eq_sum_range f N]
    simp only [cutEntropy,f,Fin.lt_def,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    ring
  have blocks (j : ℕ) (hj : j < i) (m : ℕ) (lo : start δ j ≤ m) (hi : m < start δ (j+1)) :
      f m = g j := by
    have mN : m < N := hi.trans_le (((start_strict pos).monotone hj).trans room.le)
    have count := cut_tail δ pos room ⟨m,mN⟩ j hj.le lo (fun _ => hi)
    change (T.filter (fun t => m<t.val)).card = _ at count
    simp only [f,count,quotient j hj.le]
  have last (m : ℕ) (lo : start δ i ≤ m) (hi : m < N) : f m = g i := by
    have count := cut_tail δ pos room ⟨m,hi⟩ i le_rfl lo (by omega)
    change (T.filter (fun t => m<t.val)).card = _ at count
    simp only [f,count,zero,Nat.sub_self,Nat.add_zero,sub_self]
  rw [total,sum_runs f g δ room.le blocks last,zero,mul_zero,add_zero,exp_sum]
  apply prod_congr rfl
  intro j _
  rw [exp_nat_mul]
  simp only [g,exp_log (div_pos (ratio_positive P _) (ratio_positive P _))]

end
end EntropyTuran.Tents
