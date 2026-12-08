import KKEntropy.Joints.Polytope
import Kakeya.IndexCounts
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.Analysis.SpecificLimits.Basic

namespace KKEntropy.Joints
open Kakeya MeasureTheory Set Finset Metric Filter
open scoped Classical Topology
noncomputable section
variable {d : ℕ}

private def gridCell (n : ℕ) (a : Exponent d) : Set (Fin d → ℝ) :=
  Set.univ.pi fun i => Ioc ((a i:ℝ)/n) (((a i:ℝ)+1)/n)

private theorem cells_disjoint {n : ℕ} (hn : 0<n) {a b : Exponent d} (ne : a≠b) :
    Disjoint (gridCell n a) (gridCell n b) := by
  apply Set.disjoint_left.mpr
  intro x ha hb
  apply ne
  ext i
  have xa := ha i (Set.mem_univ _)
  have xb := hb i (Set.mem_univ _)
  have np : (0:ℝ)<n := by exact_mod_cast hn
  have upper : ∀ (k j : ℕ), (k:ℝ)/n < ((j:ℝ)+1)/n → k≤j := by
    intro k j h
    have lt := (div_lt_div_iff_of_pos_right np).1 h
    exact Nat.le_of_lt_succ (by exact_mod_cast lt)
  exact le_antisymm (upper _ _ (xa.1.trans_le xb.2)) (upper _ _ (xb.1.trans_le xa.2))

private theorem cell_measure {n : ℕ} (hn : 0<n) (a : Exponent d) :
    volume.real (gridCell n a)=(1/(n:ℝ))^d := by
  have np : (0:ℝ)<n := by exact_mod_cast hn
  have le : (fun i => (a i:ℝ)/n) ≤ (fun i => ((a i:ℝ)+1)/n) := fun i =>
    div_le_div_of_nonneg_right (by linarith) np.le
  rw [measureReal_def,gridCell,Real.volume_pi_Ioc_toReal le]
  simp only [← sub_div,add_sub_cancel_left,Finset.prod_const,Finset.card_univ,Fintype.card_fin]

/-- A grid cell based at a point of a compact set lies in its 1/n-neighborhood.
Adding the disjoint cell volumes bounds any finite set of lattice tests. -/
theorem count_grid_le {n : ℕ} (hn : 0<n) (A : Finset (Exponent d)) {E : Set (Fin d → ℝ)}
    (compact : IsCompact E) (inside : ∀ a∈A, (fun i => (a i:ℝ)/n)∈E) :
    (A.card:ℝ)*(1/(n:ℝ))^d ≤ volume.real (cthickening (1/n) E) := by
  classical
  have np : (0:ℝ)<n := by exact_mod_cast hn
  have sub : (⋃ a∈A, gridCell n a) ⊆ cthickening (1/n) E := by
    intro x hx
    obtain ⟨a,ha,hx⟩ := Set.mem_iUnion₂.mp hx
    apply mem_cthickening_of_dist_le x _ _ _ (inside a ha)
    apply (dist_pi_le_iff (by positivity)).2
    intro i
    have bounds := hx i (Set.mem_univ _)
    rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr bounds.1.le)]
    have hi := bounds.2
    rw [add_div] at hi
    linarith
  have fin (a : Exponent d) : volume (gridCell n a)≠⊤ := by
    rw [gridCell,Real.volume_pi_Ioc]
    exact ENNReal.prod_ne_top fun _ _ => ENNReal.ofReal_ne_top
  have vol := measureReal_mono (μ:=volume) sub compact.isBounded.cthickening.measure_lt_top.ne
  rw [measureReal_biUnion_finset (fun _ _ _ _ ne => cells_disjoint hn ne)
    (fun _ _ => MeasurableSet.pi Set.countable_univ (fun _ _ => measurableSet_Ioc))
    (fun a _ => fin a)] at vol
  simpa only [cell_measure hn,sum_const,nsmul_eq_mul] using vol

theorem tendsto_grid_volume {E : Set (Fin d → ℝ)} (compact : IsCompact E) :
    Tendsto (fun n : ℕ => volume.real (cthickening (1/(n:ℝ)) E)) atTop (𝓝 (volume.real E)) := by
  have measure := (tendsto_measure_cthickening_of_isCompact (μ:=volume) compact).comp
    tendsto_one_div_atTop_nhds_zero_nat
  exact (ENNReal.continuousAt_toReal compact.measure_ne_top).tendsto.comp measure

end
end KKEntropy.Joints
