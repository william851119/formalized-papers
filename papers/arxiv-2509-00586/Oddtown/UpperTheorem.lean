import Oddtown.UpperComponents
import Oddtown.UpperConstants

namespace Oddtown
open Finset Module Submodule
open scoped Classical
noncomputable section

/-- The logarithmic form of (14). It applies to every nonempty family
of rows with vanishing self-product in this prime-power component. -/
theorem component_log_bound {α : Type*} [Fintype α] [DecidableEq α]
    {ℓ p : ℕ} {F : Finset (Finset α)} (odd : IsOddtown ℓ F) (hp : p∈ℓ.primeFactors)
    (positive : 0<(inactive F ℓ p).card) :
    ((active F ℓ p).card:ℝ) ≤ (Fintype.card α:ℝ)-2*log₂ (inactive F ℓ p).card := by
  letI : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
  let d := finrank (ZMod p) (span (ZMod p) (Set.range (fun A : inactive F ℓ p => indicator (ZMod p) A.val)))
  have cb : (inactive F ℓ p).card ≤ 2^d := cube_bound (ZMod p) _
  have dim : (active F ℓ p).card+2*d≤Fintype.card α := component_rank_bound odd hp
  have realDim : ((active F ℓ p).card:ℝ)+2*(d:ℝ) ≤ Fintype.card α := by exact_mod_cast dim
  have logged := Real.logb_le_logb_of_le (b:=2) (by norm_num)
    (by exact_mod_cast positive : (0:ℝ)<(inactive F ℓ p).card)
    (by exact_mod_cast cb : ((inactive F ℓ p).card:ℝ)≤(2:ℝ)^d)
  rw [Real.logb_pow,Real.logb_self_eq_one (by norm_num),mul_one] at logged
  dsimp [log₂]
  linarith

private theorem sum_components {ℓ n : ℕ} {F : Finset (Finset (Fin n))}
    (pos : 0<ℓ) (odd : IsOddtown ℓ F) (t : ℝ)
    (bound : ∀ p∈ℓ.primeFactors, ((active F ℓ p).card:ℝ) ≤ t) :
    (F.card:ℝ) ≤ (ℓ.primeFactors.card:ℝ)*t := by
  have cover := (Nat.cast_le (α:=ℝ)).mpr (cover_bound pos odd)
  rw [Nat.cast_sum] at cover
  exact cover.trans (by simpa only [sum_const,nsmul_eq_mul] using sum_le_sum bound)

/-- Theorem 1.2 for every individual Oddtown, including the finite
small-complement cases which account for the absolute additive constant. -/
theorem theorem1_2_family {ℓ n : ℕ} (pos : 0<ℓ) (composite : 2≤ℓ.primeFactors.card)
    (hn : 4≤n) (F : Finset (Finset (Fin n))) (odd : IsOddtown ℓ F) :
    (F.card:ℝ) ≤ (ℓ.primeFactors.card:ℝ)*n - 2*ℓ.primeFactors.card*log₂ n+11 := by
  let ω := ℓ.primeFactors.card
  change (F.card:ℝ) ≤ (ω:ℝ)*n-2*ω*log₂ n+11
  obtain ⟨basic,six,eight⟩ := theorem1_2_constants hn
  have halfpos : 0<(n:ℝ)/2 := by positivity
  have total (p) (hp : p∈ℓ.primeFactors) :
      (F.card:ℝ) ≤ (n:ℝ)+(inactive F ℓ p).card := by
    have cap : (active F ℓ p).card≤n := by simpa using component_bound odd hp
    have eq := active_add_inactive F ℓ p
    exact_mod_cast (show F.card≤n+(inactive F ℓ p).card by omega)
  have log_mono {x y : ℝ} (xp : 0<x) (xy : x≤y) : log₂ x ≤ log₂ y :=
    Real.logb_le_logb_of_le (by norm_num) xp xy
  by_cases multi : 3≤ω
  · by_cases small : ∃ p∈ℓ.primeFactors, (inactive F ℓ p).card≤n
    · obtain ⟨p,hp,h⟩ := small
      have hi : ((inactive F ℓ p).card:ℝ)≤n := by exact_mod_cast h
      have comp : (3:ℝ)≤ω := by exact_mod_cast multi
      have term := mul_le_mul_of_nonneg_right comp (sub_nonneg.mpr basic)
      linarith [total p hp]
    · have estimate := sum_components pos odd ((n:ℝ)-2*log₂ n) (by
        intro p hp
        have high : n<(inactive F ℓ p).card := lt_of_not_ge (fun h => small ⟨p,hp,h⟩)
        have log := log_mono (by linarith : 0<(n:ℝ)) (by exact_mod_cast high.le : (n:ℝ)≤(inactive F ℓ p).card)
        simpa only [Fintype.card_fin] using (component_log_bound odd hp (by omega)).trans
          (sub_le_sub_left (mul_le_mul_of_nonneg_left log (by norm_num)) _))
      change (F.card:ℝ)≤ω*((n:ℝ)-2*log₂ n) at estimate
      linarith
  · have two : ω=2 := by change 2≤ω at composite; omega
    rw [two]
    norm_num only [Nat.cast_ofNat,show (2:ℝ)*2=4 by norm_num]
    by_cases small : ∃ p∈ℓ.primeFactors, ((inactive F ℓ p).card:ℝ)≤(n:ℝ)/2
    · obtain ⟨p,hp,h⟩ := small
      linarith [total p hp]
    · have half : log₂ ((n:ℝ)/2)=log₂ n-1 := by
        rw [log₂,Real.logb_div (by linarith) (by norm_num),Real.logb_self_eq_one (by norm_num)]
        rfl
      have estimate := sum_components pos odd ((n:ℝ)-2*log₂ n+2) (by
        intro p hp
        have high : (n:ℝ)/2 < (inactive F ℓ p).card := lt_of_not_ge (fun h => small ⟨p,hp,h⟩)
        have positive : 0<(inactive F ℓ p).card := by exact_mod_cast halfpos.trans high
        have log := log_mono halfpos high.le
        rw [half] at log
        have cap := component_log_bound odd hp positive
        rw [Fintype.card_fin] at cap
        linarith)
      change (F.card:ℝ)≤ω*((n:ℝ)-2*log₂ n+2) at estimate
      rw [two] at estimate
      norm_num only [Nat.cast_ofNat] at estimate
      linarith

/-- Theorem 1.2 for the extremal function f_ℓ(n) and base-two logarithm. -/
theorem theorem1_2 {ℓ n : ℕ} (pos : 0<ℓ) (composite : 2≤ℓ.primeFactors.card) (hn : 4≤n) :
    (maxSize ℓ n:ℝ) ≤ (ℓ.primeFactors.card:ℝ)*n-2*ℓ.primeFactors.card*log₂ n+11 := by
  obtain ⟨F,odd,eq⟩ := exists_maxSize ℓ n
  simpa only [←eq] using theorem1_2_family pos composite hn F odd

end
end Oddtown
