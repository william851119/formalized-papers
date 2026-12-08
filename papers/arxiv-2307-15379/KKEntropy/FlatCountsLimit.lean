import KKEntropy.FlatCountsHandicap
import CliquePowers.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real

namespace KKEntropy.Questions.FlatCounts
open Function Filter Finset CliquePowers
open scoped Topology
noncomputable section

private theorem choose_scale (k s : ℕ) : Tendsto (fun n : ℕ => ((n+s).choose k:ℝ)/((n:ℝ)+1)^k)
    atTop (𝓝 (1/(k.factorial:ℝ))) := by
  have den : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have term (i : ℕ) : Tendsto (fun n : ℕ => 1+((s:ℝ)-i-1)/((n:ℝ)+1)) atTop (𝓝 (1:ℝ)) := by
    simpa using (tendsto_const_nhds (x:=(1:ℝ))).add (den.const_div_atTop ((s:ℝ)-i-1))
  have lim := (tendsto_finsetProd (range k) (fun i _ => term i)).div_const (k.factorial:ℝ)
  simp only [prod_const_one] at lim
  apply lim.congr
  intro n
  rw [←realChoose_natCast,realChoose,falling]
  push_cast
  have eq (i : ℕ) : 1+((s:ℝ)-i-1)/((n:ℝ)+1)=(n+s-i)/((n:ℝ)+1) := by field_simp; ring
  simp only [eq,prod_div_distrib,prod_const,card_range]
  ring

private theorem capacity_scale (k : ℕ) : Tendsto (fun n : ℕ => (capacity n k:ℝ)/((n:ℝ)+1)^k)
    atTop (𝓝 (1/(k.factorial:ℝ))) := by
  simpa only [capacity,Nat.add_assoc,Nat.add_comm 1 k] using choose_scale k (k+1)

private theorem gain_scale (k : ℕ) : Tendsto (fun n : ℕ => (gain n k:ℝ)/((n:ℝ)+1)^k)
    atTop (𝓝 0) := by
  have h := (capacity_scale k).sub (choose_scale k k)
  rw [sub_self] at h
  apply h.congr
  intro n
  have le : (n+k).choose k≤capacity n k := Nat.choose_le_choose k (by omega)
  simp only [gain,Nat.cast_sub le,sub_div]

def jointScale (D : Fin 3→ℕ) (J r n : ℕ) : ℝ :=
  (((n+1+r).choose r:ℝ)-(J:ℝ)^2*(variation D J n:ℝ))/(∏ i,(capacity n (D i):ℝ))

/-- The finite-degree parameter-counting coefficient converges to the
reciprocal multinomial coefficient for the three flat dimensions. -/
theorem jointScale_limit (D : Fin 3→ℕ) (J r : ℕ) (dims : D 0+D 1+D 2=r) :
    Tendsto (jointScale D J r) atTop (𝓝 (((∏i,(D i).factorial:ℕ):ℝ)/(r.factorial:ℝ))) := by
  let norm (n m : ℕ) := ((n:ℝ)+1)^m
  let c (i : Fin 3) (n : ℕ) := (capacity n (D i):ℝ)/norm n (D i)
  let g (i : Fin 3) (n : ℕ) := (gain n (D i):ℝ)/norm n (D i)
  have hc (i) : Tendsto (c i) atTop (𝓝 (1/((D i).factorial:ℝ))) := capacity_scale _
  have hg (i) : Tendsto (g i) atTop (𝓝 0) := gain_scale _
  have err := (((((hg 0).mul (hc 1)).mul (hc 2)).add (((hc 0).mul (hg 1)).mul (hc 2))).add
    (((hc 0).mul (hc 1)).mul (hg 2))).const_mul ((J:ℝ)^3)
  simp only [zero_mul,mul_zero,add_zero] at err
  have den := ((hc 0).mul (hc 1)).mul (hc 2)
  have nonzero : (1/((D 0).factorial:ℝ))*(1/((D 1).factorial:ℝ))*(1/((D 2).factorial:ℝ))≠0 := by positivity
  have lim := ((capacity_scale r).sub err).div den nonzero
  simp only [sub_zero] at lim
  have value : (1/(r.factorial:ℝ))/(1/((D 0).factorial:ℝ)*(1/((D 1).factorial:ℝ))*(1/((D 2).factorial:ℝ)))=
      ((∏ i,(D i).factorial:ℕ):ℝ)/(r.factorial:ℝ) := by
    rw [Fin.prod_univ_three]; push_cast; simp [div_eq_mul_inv]; ring
  rw [value] at lim
  apply lim.congr
  intro n
  change (((capacity n r:ℝ)/norm n r)-(J:ℝ)^3*
    (g 0 n*c 1 n*c 2 n+c 0 n*g 1 n*c 2 n+c 0 n*c 1 n*g 2 n))/
      (c 0 n*c 1 n*c 2 n) = _
  have norms : norm n r=norm n (D 0)*norm n (D 1)*norm n (D 2) := by rw [←dims]; simp [norm,pow_add]
  have nn (i) : norm n (D i)≠0 := by dsimp [norm]; positivity
  have positive (i : Fin 3) : (capacity n (D i):ℝ)≠0 := Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega : D i≤n+1+D i)).ne'
  dsimp only [c,g,jointScale]
  rw [←show capacity n r=(n+1+r).choose r from rfl,norms,Fin.prod_univ_three]
  simp only [variation,Nat.cast_mul,Nat.cast_add]
  field_simp [nn,positive]

end
end KKEntropy.Questions.FlatCounts
