import Spread.Spreadness
import Mathlib.Analysis.SpecificLimits.Basic

namespace Spread
open MvPolynomial Filter
open scoped Topology
noncomputable section
variable {F : Type*} [Field F] {ι : Type*} [Fintype ι] {r : ℕ}

private theorem vanish_power (x : Fin r → F) (f : MvPolynomial (Fin r) F)
    {n : ℕ} (van : Kakeya.Vanishes n x f) (k : ℕ) : Kakeya.Vanishes (n*k) x (f^k) := by
  rw [Kakeya.vanishes_iff_mem] at van ⊢
  rw [pow_mul]
  exact Ideal.pow_mem_pow van k

/-- Taking powers upgrades the asymptotic definition to the strict degree
threshold at every positive multiplicity. -/
theorem PointsSpread.zero_of_degree_lt {p : ι → Fin r → F} (hs : PointsSpread p) (n : ℕ) (hn : 0<n)
    (f : MvPolynomial (Fin r) F) (small : (f.totalDegree:ℝ)<(Fintype.card ι:ℝ)^(1/(r:ℝ))*n)
    (van : ∀ i,Kakeya.Vanishes n (p i) f) : f=0 := by
  let a : ℝ:=(Fintype.card ι:ℝ)^(1/(r:ℝ))
  have mx : 0<a*n := lt_of_le_of_lt (Nat.cast_nonneg _) small
  let ε := (a*n-f.totalDegree)/(2*(a*n))
  have ep : 0<ε := div_pos (sub_pos.mpr small) (by positivity)
  have strict : (f.totalDegree:ℝ)<(1-ε)*a*n := by
    have eq : ε*(a*n)=(a*n-f.totalDegree)/2 := by
      dsimp [ε]
      rw [div_mul_eq_mul_div, mul_div_mul_right _ _ mx.ne']
    nlinarith
  obtain ⟨N,H⟩:=hs ε ep
  let k:=N+1
  have km : k≤n*k := by simpa using Nat.mul_le_mul_right k hn
  have high : N<n*k := by dsimp [k] at km ⊢; omega
  have h := H (n*k) high (f^k) (by
    have d : ((f^k).totalDegree:ℝ)≤(k:ℝ)*f.totalDegree := by exact_mod_cast totalDegree_pow f k
    apply d.trans_lt
    have kp : (0:ℝ)<k := by dsimp [k]; positivity
    have m:=mul_lt_mul_of_pos_left strict kp
    push_cast
    change _ < (1-ε)*a*((n:ℝ)*k)
    linarith only [m]) (fun i ↦ vanish_power _ _ (van i) k)
  exact eq_zero_of_pow_eq_zero h

/-- The degree sequence cited in the proof of Proposition 3.3, including
its exact limiting ratio and its point-jet property. -/
theorem spread_degree_sequence {p : ι → Fin r → F} (hp : PointsSpread p) [Nonempty ι] :
    ∃ D : ℕ → ℕ,
      (∀ n,0<n → 0<D n) ∧
      Tendsto (fun n : ℕ ↦ (D n:ℝ)/n) atTop (𝓝 ((Fintype.card ι:ℝ)^(1/(r:ℝ)))) ∧
      ∀ n,0<n → ∀ f : MvPolynomial (Fin r) F, f.totalDegree<D n →
        (∀ i,Kakeya.Vanishes n (p i) f) → f=0 := by
  let a : ℝ:=(Fintype.card ι:ℝ)^(1/(r:ℝ))
  have hp' : 0<a := Real.rpow_pos_of_pos (Nat.cast_pos.mpr Fintype.card_pos) _
  refine ⟨fun n ↦ ⌈a*(n:ℝ)⌉₊,fun n hn ↦ Nat.ceil_pos.mpr (mul_pos hp' (Nat.cast_pos.mpr hn)),?_,?_⟩
  · exact (tendsto_nat_ceil_mul_div_atTop hp'.le).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  · intro n hn f hf van
    exact hp.zero_of_degree_lt n hn f (Nat.lt_ceil.mp hf) van

end
end Spread
