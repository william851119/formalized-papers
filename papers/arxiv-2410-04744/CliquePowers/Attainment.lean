import CliquePowers.HyperCopies
import CliquePowers.GraphOptimum

namespace CliquePowers

open Finset
noncomputable section

/-- If the optimizer is an integer u, the copies achieve the graph ratio exactly. -/
theorem completeCopies_attain_ratio (q t : ℕ) {u : ℕ} (hu : 2≤u) (ht : 0<t) (p : ℝ) :
    (cliqueCount (completeCopies q u) t : ℝ) =
      graphRatio t p u * degreePower (completeCopies q u) p := by
  have hu' : (1:ℝ)<u := by exact_mod_cast hu
  have h₁ : (u:ℝ)≠0 := by linarith
  have h₂ : ((u:ℝ)-1)^p≠0 := (Real.rpow_pos_of_pos (by linarith) p).ne'
  rw [completeCopies_cliqueCount _ _ _ ht,completeCopies_degreePower,graphRatio,realChoose_natCast,
    Nat.cast_sub (by omega : 1≤u),Nat.cast_one,Nat.cast_mul]
  field_simp

/-- The fixed-order witness has q u vertices and exactly (q u/u) choose(u,t) cliques. -/
theorem completeCopies_attain_fixed (q t : ℕ) {u : ℕ} (hu : 0<u) (ht : 0<t) :
    (cliqueCount (completeCopies q u) t : ℝ) =
      (Fintype.card (Fin q × Fin u) : ℝ)/u * realChoose u t := by
  have h : (u:ℝ)≠0 := (Nat.cast_pos.mpr hu).ne'
  rw [completeCopies_cliqueCount _ _ _ ht, realChoose_natCast]
  simp [h]

/-- Attainment of the hypergraph ratio for an integral optimizer, including one copy. -/
theorem hyperCopies_attain_ratio (q : ℕ) {u r t j : ℕ} (hj : 0<j) (hr : j<r)
    (ht : r≤t) (hu : t≤u) {p : ℝ} (hp : 0<p) :
    ((hyperCliques (hyperCopies q u r) r t).card : ℝ) =
      hyperRatio t r j p u * hyperPower (hyperCopies q u r) j p := by
  have hA : (u.choose j : ℝ)≠0 := (Nat.cast_pos.mpr (Nat.choose_pos (by omega))).ne'
  have hB : (((u-j).choose (r-j) : ℝ))^p≠0 :=
    (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Nat.choose_pos (by omega))) p).ne'
  rw [hyperCopies_cliqueCount _ _ (by omega) ht,hyperCopies_power _ _ hj hr.le hp,hyperRatio,
    ←Nat.cast_sub (by omega : j≤u),realChoose_natCast,realChoose_natCast,realChoose_natCast,
    Nat.cast_mul]
  field_simp

end
end CliquePowers
