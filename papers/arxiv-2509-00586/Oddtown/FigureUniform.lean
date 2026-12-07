import Oddtown.FigureUniformMatrix
import Oddtown.SharpUpper

namespace Oddtown
open Finset Filter
open scoped Classical
noncomputable section

private theorem uniform_good_bound {η ε : ℝ} (imp : UniformMatrixImprovement η)
    (ep : 0<ε) (leη : ε≤η) (small : ε≤1/5)
    {n ℓ p : ℕ} {F : Finset (Finset (Fin n))} (ell : 0<ℓ)
    (threshold : 36*log₂ ℓ+5≤log₂ n) (positive : 0<n) (odd : IsOddtown ℓ F)
    (member : p∈oddDivisors ℓ) (good : p∉badPrimes F ℓ)
    (large : (n:ℝ)/2 < (inactive F ℓ p).card) :
    ((active F ℓ p).card:ℝ) ≤ n-(2+2*ε)*log₂ n+8 := by
  have hp := (mem_erase.mp member).2
  have p2 := (mem_erase.mp member).1
  have prime := Nat.prime_of_mem_primeFactors hp
  letI : Fact p.Prime := ⟨prime⟩
  let G := inactive F ℓ p
  let d := componentDim p G
  have p3 : 3≤p := by have := prime.two_le; omega
  have np : (0:ℝ)<n := by exact_mod_cast positive
  have half := Real.logb_le_logb_of_le (b:=2) (by norm_num) (half_pos np) large.le
  have gl : log₂ n-1≤log₂ G.card := by
    simpa [G,log₂,Real.logb_div np.ne' (by norm_num : (2:ℝ)≠0)] using half
  have cube : (G.card:ℝ)≤(2:ℝ)^d := by exact_mod_cast cube_bound (ZMod p) G
  have gd : log₂ G.card≤d := by
    have gp : (0:ℝ)<G.card := (half_pos np).trans large
    simpa [log₂,Real.logb_pow] using Real.logb_le_logb_of_le (b:=2) (by norm_num) gp cube
  have lp : log₂ p≤log₂ ℓ := Real.logb_le_logb_of_le (by norm_num)
    (by exact_mod_cast prime.pos) (by exact_mod_cast Nat.le_of_dvd ell (Nat.dvd_of_mem_primeFactors hp))
  have lpos : 0≤log₂ ℓ := Real.logb_nonneg (by norm_num) (by exact_mod_cast ell)
  have ln : 0≤log₂ n := by linarith
  have rank : (1+ε)*log₂ n-4≤d := by
    by_cases hi : (d:ℝ)≤3*log₂ (columnCount G)
    · have used := uniform_incidence_estimate imp p3 G (by change _ ≤ (d:ℝ); linarith) hi
      change (1+η)*(log₂ G.card-2)≤d at used
      have shrink := mul_le_mul_of_nonneg_right (add_le_add_left leη 1)
        (show 0≤log₂ G.card-2 by linarith)
      nlinarith only [used,shrink,small,mul_le_mul_of_nonneg_left gl (show 0≤1+ε by linarith)]
    · have many : (n:ℝ)^(2/5:ℝ)≤columnCount G :=
        le_of_not_gt (fun short => good (mem_filter.mpr ⟨hp,p2,short⟩))
      have logs := Real.logb_le_logb_of_le (b:=2) (by norm_num) (Real.rpow_pos_of_pos np _) many
      rw [Real.logb_rpow_eq_mul_logb_of_pos np] at logs
      change 2/5*log₂ n≤log₂ (columnCount G) at logs
      nlinarith only [lt_of_not_ge hi,logs,mul_le_mul_of_nonneg_right small ln]
  have cap := component_rank_bound odd hp
  change (active F ℓ p).card+2*d≤Fintype.card (Fin n) at cap
  rw [Fintype.card_fin] at cap
  have realCap : ((active F ℓ p).card:ℝ)+2*(d:ℝ)≤n := by exact_mod_cast cap
  linarith

/-- The conditional implication following Figure 1. An absolute
improvement of Lemma 3.3 would give an absolute saving in Theorem 1.3.
The threshold on n may still depend on the modulus. -/
theorem uniform_saving_of_uniform_rank (hyp : ∃ η : ℝ, 0<η ∧ UniformMatrixImprovement η) :
    ∃ ε : ℝ, 0<ε ∧ ∀ ℓ : ℕ, 0<ℓ → 2≤(oddDivisors ℓ).card →
      ∃ N : ℕ, ∀ n≥N, (maxSize ℓ n:ℝ)≤ℓ.primeFactors.card*(n:ℝ) -
        (2*ℓ.primeFactors.card+ε)*log₂ n := by
  obtain ⟨η,positive,imp⟩ := hyp
  let ε := min η (1/5)
  have ep : 0<ε := lt_min positive (by norm_num)
  refine ⟨ε,ep,fun ℓ ell two => ?_⟩
  let P := ℓ.primeFactors
  let w : ℝ := P.card
  let K := 2*w+ε
  have wp : 2≤w := by
    have sub : oddDivisors ℓ⊆P := erase_subset ..
    dsimp [w]
    exact_mod_cast two.trans (card_le_card sub)
  have logs : Tendsto (fun n : ℕ => log₂ n) atTop atTop :=
    (Real.tendsto_logb_atTop (b:=2) (by norm_num)).comp tendsto_natCast_atTop_atTop
  apply eventually_atTop.mp
  filter_upwards [eventually_ge_atTop 1,logs.eventually_ge_atTop (36*log₂ ℓ+5),
    logs.eventually_ge_atTop (8*w/ε),
    log_cost_below_power (2*K) (2*w*ℓ) (show (0:ℝ)<1/5 by norm_num)] with n hn threshold absorb poly
  have nr : (1:ℝ)≤n := by exact_mod_cast hn
  have ln : 0≤log₂ n := Real.logb_nonneg (by norm_num) nr
  have power : (n:ℝ)^(1/5:ℝ)≤n := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le nr (by norm_num : (1/5:ℝ)≤1)
  have wl : 0≤w*(ℓ:ℝ) := mul_nonneg (by linarith) (Nat.cast_nonneg _)
  have cost : 0≤K*log₂ n := mul_nonneg (by dsimp [K]; linarith) ln
  obtain ⟨F,odd,attains⟩ := exists_maxSize ℓ n
  rw [←attains]
  change (F.card:ℝ)≤w*n-K*log₂ n
  by_cases large : ∀ p∈P, (n:ℝ)/2<(inactive F ℓ p).card
  · rcases lemma3_4 hn ell odd with few|saved
    · have ex := Finset.exists_mem_notMem_of_card_lt_card (s:=badPrimes F ℓ)
        (t:=oddDivisors ℓ) (by omega)
      obtain ⟨p,member,good⟩ := ex
      have hp : p∈P := (mem_erase.mp member).2
      have special := uniform_good_bound imp ep (min_le_left ..) (min_le_right ..)
        ell threshold hn odd member good (large p hp)
      have point (q) (hq : q∈P) : ((active F ℓ q).card:ℝ) ≤
          (n:ℝ)-2*log₂ n+8-(if q=p then 2*ε*log₂ n else 0) := by
        by_cases same : q=p
        · subst q; rw [if_pos rfl]; linarith
        · rw [if_neg same]; linarith [basic_component_estimate hn odd hq (large q hq)]
      have sum := sum_le_sum point
      rw [sum_sub_distrib,sum_const,nsmul_eq_mul] at sum
      simp only [sum_ite_eq',hp,if_true] at sum
      have cover := (Nat.cast_le (α:=ℝ)).mpr (cover_bound ell odd)
      rw [Nat.cast_sum] at cover
      change (F.card:ℝ)≤ ∑ p∈P,((active F ℓ p).card:ℝ) at cover
      change _≤w*_ - _ at sum
      dsimp only [K]
      nlinarith only [cover,sum,(div_le_iff₀ ep).mp absorb]
    · change (F.card:ℝ)≤w*n-(n:ℝ)^(1/5:ℝ)+w*ℓ at saved
      linarith
  · push Not at large
    obtain ⟨p,hp,small⟩ := large
    have bound : (active F ℓ p).card≤n := by simpa using component_bound odd hp
    have sum := active_add_inactive F ℓ p
    have h : (F.card:ℝ)≤(n:ℝ)+(inactive F ℓ p).card := by
      exact_mod_cast (show F.card≤n+(inactive F ℓ p).card by omega)
    nlinarith only [h,small,poly,power,wl,mul_le_mul_of_nonneg_right wp (by positivity : 0≤(n:ℝ))]

end
end Oddtown
