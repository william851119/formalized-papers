import CliquePowers.Basic
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

namespace CliquePowers

open Finset
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Erasing the specified vertex sends a containing clique injectively into its neighborhood. -/
theorem through_vertex_le (v : V) (k : ℕ) :
    ((G.cliqueFinset (k+1)).filter fun s => v ∈ s).card ≤ (G.degree v).choose k := by
  rw [← G.card_neighborFinset_eq_degree, ← card_powersetCard]
  apply card_le_card_of_injOn (fun s => s.erase v)
  · intro s hs
    obtain ⟨hc, hv⟩ := mem_filter.mp hs
    have h := SimpleGraph.mem_cliqueFinset_iff.mp hc
    refine mem_powersetCard.mpr ⟨?_, by rw [card_erase_of_mem hv, h.card_eq]; omega⟩
    intro w hw
    obtain ⟨hne, hw⟩ := mem_erase.mp hw
    exact (G.mem_neighborFinset v w).mpr (h.isClique hv hw hne.symm)
  · intro s hs w hw he
    simpa only [insert_erase (mem_filter.mp hs).2, insert_erase (mem_filter.mp hw).2]
      using congrArg (insert v) he

/-- Double counting incidences between vertices and cliques, as used in Section 4.2. -/
theorem neighborhood_count (k : ℕ) :
    cliqueCount G (k+1) * (k+1) ≤ ∑ v : V, (G.degree v).choose k := by
  let C := G.cliqueFinset (k+1)
  let incidence := fun (s : Finset V) (v : V) => v ∈ s
  calc
    _ = ∑ s ∈ C, (univ.bipartiteAbove incidence s).card := by
      apply Eq.symm
      apply sum_const_nat
      intro s hs
      simpa [incidence, bipartiteAbove] using (SimpleGraph.mem_cliqueFinset_iff.mp hs).card_eq
    _ = _ := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow incidence
    _ ≤ _ := sum_le_sum fun v _ => through_vertex_le G v k

omit [DecidableEq V] in
theorem degreePower_nonneg (p : ℝ) : 0 ≤ degreePower G p :=
  sum_nonneg fun _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _

omit [DecidableEq V] in
theorem degreePower_le_of_norm {p C : ℝ} (hp : 0 < p) (hb : degreeNorm G p ≤ C) :
    degreePower G p ≤ C ^ p := by
  have h := Real.rpow_le_rpow (Real.rpow_nonneg (degreePower_nonneg G p) _) hb hp.le
  simpa [degreeNorm, ← Real.rpow_mul (degreePower_nonneg G p), hp.ne'] using h

/-- The integer maximum in Theorem 3(ii) bounds each term of the incidence count. -/
theorem neighborhood_ratio_bound {k s : ℕ} {p : ℝ} (hk : 0 < k)
    (hs : k+1 ≤ s)
    (hmax : ∀ d : ℕ, k+1 ≤ d → graphRatio (k+1) p d ≤ graphRatio (k+1) p s) :
    (cliqueCount G (k+1) : ℝ) ≤ graphRatio (k+1) p s * degreePower G p := by
  have hr : 0 ≤ graphRatio (k+1) p s := by
    rw [graphRatio, realChoose_natCast]
    have hs' : (1 : ℝ) ≤ s := by exact_mod_cast (show 1 ≤ s by omega)
    positivity
  have hcount : (cliqueCount G (k+1) : ℝ) * (k+1 : ℕ) ≤
      ∑ v : V, ((G.degree v).choose k : ℝ) := by exact_mod_cast neighborhood_count G k
  have hk' : 0 < ((k+1 : ℕ) : ℝ) := by positivity
  apply (le_of_mul_le_mul_right (a := ((k+1 : ℕ) : ℝ)) ?_ hk')
  rw [degreePower, mul_sum, sum_mul]
  refine hcount.trans (sum_le_sum fun v _ => ?_)
  let d := G.degree v
  change (d.choose k : ℝ) ≤ graphRatio (k+1) p s * (d:ℝ)^p * ((k+1 : ℕ) : ℝ)
  by_cases hd : k ≤ d
  · have hd' : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
    have h := hmax (d+1) (by omega)
    rw [graphRatio, realChoose_natCast, Nat.cast_add_one, add_sub_cancel_right] at h
    have h := (div_le_iff₀ (mul_pos (by positivity) (Real.rpow_pos_of_pos hd' _))).mp h
    have hi : ((d+1 : ℕ) : ℝ) * (d.choose k : ℝ) =
        ((d+1).choose (k+1) : ℝ) * ((k+1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.add_one_mul_choose_eq d k
    apply (le_of_mul_le_mul_left (a := ((d+1 : ℕ) : ℝ)) ?_ (by positivity))
    rw [hi]
    push_cast at *
    nlinarith [mul_le_mul_of_nonneg_right h hk'.le]
  · rw [Nat.choose_eq_zero_of_lt (by omega : d < k), Nat.cast_zero]
    positivity

end CliquePowers
