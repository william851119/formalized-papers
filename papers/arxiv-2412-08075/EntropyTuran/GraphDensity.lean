import EntropyTuran.CenterEvents
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace EntropyTuran
open Finset SimpleGraph Filter
open scoped BigOperators Topology

noncomputable section
variable {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

private def meanCenters (n : ℕ) : ℝ :=
  ((∑ x : Fin n → V, (centers G n x).card : ℕ) : ℝ) / (Fintype.card V : ℝ)^n

private theorem meanCenters_succ (n : ℕ) :
    meanCenters G (n+1) = meanCenters G n + homDensity G (star n) := by
  have hn : (Fintype.card V : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [meanCenters, total_centers_succ, meanCenters, homDensity]
  simp only [Nat.cast_add, Nat.cast_mul, Fintype.card_option, Fintype.card_fin, pow_succ]
  field_simp

theorem sum_star_densities_le {r : ℕ} (free : G.CliqueFree (r+1)) (n : ℕ) :
    (∑ i ∈ range n, homDensity G (star i)) ≤ r := by
  have count : ∑ i ∈ range n, homDensity G (star i) = meanCenters G n := by
    induction n with
    | zero => simp [meanCenters, centers]
    | succ n ih => rw [sum_range_succ, ih, meanCenters_succ]
  have h := sum_le_sum (s := (univ : Finset (Fin n → V)))
    (fun x _ => center_count_le G free n x)
  simp only [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul] at h
  have npos : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  rw [count, meanCenters, div_le_iff₀ (pow_pos npos _)]
  rw [mul_comm]
  exact_mod_cast h

omit [DecidableEq V] in
private theorem one_edge_density_lt : homDensity G (star 1) < 1 := by
  have npos : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  rw [starDensity_eq_mean]
  calc
    _ < ∑ _v : V, (Fintype.card V : ℝ)⁻¹ := by
      apply sum_lt_sum_of_nonempty univ_nonempty
      intro v _
      rw [pow_one]
      exact mul_lt_of_lt_one_right (inv_pos.mpr npos)
        ((div_lt_one npos).mpr (by exact_mod_cast G.degree_lt_card_verts v))
    _ = 1 := by simp [npos.ne']

omit [Nonempty V] [DecidableEq V] in
theorem star_edge_density_eq :
    homDensity G (star 1) = 2 * (G.edgeFinset.card : ℝ) / (Fintype.card V : ℝ)^2 := by
  rw [homDensity, starHom_count]
  simp only [pow_one, G.sum_degrees_eq_twice_card_edges, Nat.cast_mul, Nat.cast_ofNat,
    Fintype.card_option, Fintype.card_fin]

/-- Section 2. Summing the probabilities for stars of every size proves the density bound. -/
theorem graph_density_upper {r : ℕ} (hr : 0 < r) (free : G.CliqueFree (r+1)) :
    2 * (G.edgeFinset.card : ℝ) / (Fintype.card V : ℝ)^2 ≤ 1 - 1 / (r : ℝ) := by
  let p := homDensity G (star 1)
  have p0 : 0 ≤ p := by dsimp [p,homDensity]; positivity
  have p1 : p < 1 := one_edge_density_lt G
  have upper (n : ℕ) : ∑ i ∈ range n, p^i ≤ (r : ℝ) :=
    (sum_le_sum (fun i _ => lemma2_1 G i)).trans (sum_star_densities_le G free n)
  have total := (hasSum_geometric_of_lt_one p0 p1).tendsto_sum_nat
  have hinv : (1-p)⁻¹ ≤ (r : ℝ) := le_of_tendsto total (Eventually.of_forall upper)
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have h : 1 ≤ (r : ℝ) * (1-p) := (div_le_iff₀ (sub_pos.mpr p1)).mp (by simpa using hinv)
  rw [← star_edge_density_eq G]
  change p ≤ _
  have := (div_le_iff₀ hr').mpr (show (1 : ℝ) ≤ (1-p)*r by linarith)
  linarith

end
end EntropyTuran
