import EntropyTuran.Tents.CutRectangle
import Mathlib.Analysis.SpecificLimits.Normed

namespace EntropyTuran.Tents
open CliquePowers CliquePowers.Entropy Finset Real Filter
open scoped Classical Topology
noncomputable section

private theorem geometric_box {I : Type*} [Fintype I] (q : I → ℝ) (pos : ∀ j,0 < q j)
    (a : ℝ) (cap : ∀ L : ℕ, 0 < L → (∏ j, ∑ t ∈ range L,(q j)^(t+1)) ≤ a) :
    (∀ j, q j < 1) ∧ (∏ j, q j / (1-q j)) ≤ a := by
  let s (L : ℕ) (j : I) := ∑ t ∈ range L,(q j)^(t+1)
  have nn (L : ℕ) (j : I) : 0 ≤ s L j := sum_nonneg (fun _ _ => pow_nonneg (pos j).le _)
  have nonzero (L : ℕ) (hl : 0 < L) (j : I) : q j ≤ s L j := by
    calc
      q j = (q j)^((0:ℕ)+1) := (pow_one _).symm
      _ ≤ s L j := single_le_sum (s:=range L) (f:=fun t => (q j)^(t+1))
        (fun _ _ => pow_nonneg (pos j).le _) (mem_range.mpr hl)
  have strict (j : I) : q j < 1 := by
    by_contra! h
    let b := ∏ v ∈ univ.erase j, q v
    have hb : 0 < b := prod_pos (fun x _ => pos x)
    obtain ⟨L,hl⟩ := exists_nat_gt (max 1 (a/b))
    have large := (le_max_right 1 (a/b)).trans_lt hl
    have natL : 0 < L := by
      have := (le_max_left 1 (a/b)).trans_lt hl
      exact_mod_cast (zero_lt_one.trans this : (0:ℝ) < L)
    have count : (L:ℝ) ≤ s L j := by
      simpa only [sum_const,card_range,nsmul_eq_mul,mul_one] using
        (sum_le_sum (s:=range L) (f:=fun _ => (1:ℝ)) (fun t _ => one_le_pow₀ h (n:=t+1)))
    have compare : b ≤ ∏ v ∈ univ.erase j,s L v := prod_le_prod (fun x _ => (pos x).le) (fun x _ => nonzero L natL x)
    have bounded := cap L natL
    change (∏ v,s L v) ≤ a at bounded
    rw [←prod_erase_mul _ _ (mem_univ j)] at bounded
    have result := (mul_le_mul compare count (Nat.cast_nonneg _) (prod_nonneg (fun x _ => nn L x))).trans bounded
    linarith only [(div_lt_iff₀ hb).mp large,result]
  refine ⟨strict,?_⟩
  have lim (j : I) : Tendsto (fun L => s L j) atTop (𝓝 (q j / (1-q j))) := by
    have h := ((hasSum_geometric_of_lt_one (pos j).le (strict j)).tendsto_sum_nat).mul_const (q j)
    simpa only [s,pow_succ,←sum_mul,div_eq_mul_inv,mul_comm (1-q j)⁻¹ (q j)] using h
  apply le_of_tendsto (tendsto_finsetProd _ (fun j _ => lim j))
  exact (eventually_gt_atTop 0).mono (fun L h => cap L h)

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Finset (Finset V)} {c i k : ℕ}

theorem cut_limit (P : Law (Ordered G (c+i+1))) (symm : Spectral.Symmetric P)
    {a : ℕ} (ha : 0 < a) (cap : CutMultiplicity G c i a) :
    (∀ j < i, ratio P (j+1) < ratio P (i+1)) ∧
    (∏ j ∈ range i,ratio P (j+1)/(ratio P (i+1)-ratio P (j+1))) ≤ a := by
  let q (j : Fin i) := ratio P (j.val+1)/ratio P (i+1)
  obtain ⟨strict,prod⟩ := geometric_box q (fun j => div_pos (ratio_positive P _) (ratio_positive P _)) a
    (cut_rectangle P symm ha cap)
  have separated (j : Fin i) : ratio P (j.val+1) < ratio P (i+1) := (div_lt_one (ratio_positive P _)).mp (strict j)
  refine ⟨fun j hj => separated ⟨j,hj⟩,?_⟩
  have factor (j : Fin i) : q j/(1-q j)=ratio P (j.val+1)/(ratio P (i+1)-ratio P (j.val+1)) := by
    dsimp only [q]
    field_simp [sub_ne_zero.mpr (ne_of_gt (separated j)),(ratio_positive P (i+1)).ne']
  rw [←Fin.prod_univ_eq_prod_range (fun j => ratio P (j+1)/(ratio P (i+1)-ratio P (j+1))) i]
  simpa only [factor] using prod

/-- Lemma 7.4. The geometric series start at exponent one; their ratios are
strictly below one as a consequence of the finite support bound. -/
theorem lemma7_4 (P : Law (Ordered G k)) (symm : Spectral.Symmetric P)
    (uni : Uniform G k) (free : TwoTentFree G k) (i : ℕ) (_hi : 0 < i) (le : i < k) :
    (∀ j < i, ratio P (j+1) < ratio P (i+1)) ∧
    (∏ j ∈ range i, ratio P (j+1)/(ratio P (i+1)-ratio P (j+1))) ≤ 1 := by
  obtain ⟨c,hc⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt le)
  have eq : k=c+i+1 := by omega
  clear hc
  subst k
  simpa only [Nat.cast_one] using cut_limit (c:=c) (i:=i) P symm (by decide : 0 < 1) (free_cutMultiplicity (c:=c) (i:=i) uni free)

end
end EntropyTuran.Tents
