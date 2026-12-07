import CliquePowers.SmallPower
import CliquePowers.OrderedProfile
import CliquePowers.Parameter
import CliquePowers.Neighborhood
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

namespace CliquePowers
open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Theorem 3(i), with the budget parameter as defined in the statement. -/
theorem theorem3i {t : ℕ} {p C u : ℝ} (ht : 3≤t) (hp : 0<p) (pt : p≤(t:ℝ)-1)
    (hC : 0<C) (bound : degreeNorm G p≤C) (hu : 0<u) (budget : C=u^(1/p)*(u-1)) :
    (cliqueCount G t : ℝ) ≤ max (realChoose u t) 0 := by
  classical
  by_cases nonempty : (G.cliqueFinset t).Nonempty
  · let ne := Ordered.inhabited nonempty (Ordered.clique_uniform G)
    have gu := graphParameter_gt_one hu hC budget
    have force := (Ordered.graph_profile_power G ne (by omega) p hp).trans (degreePower_le_of_norm G hp bound)
    rw [budget,Real.mul_rpow (Real.rpow_nonneg hu.le _) (by linarith),
      ←Real.rpow_mul hu.le] at force
    have he : 1/p*p=1 := by field_simp
    rw [he,Real.rpow_one] at force
    have hsize : 1+1+(t-2)=t := by omega
    have raw := entropy_clique_bound (Ordered.profile ne) (j:=1) (m:=1) (n:=t-2)
      (K:=(G.cliqueFinset t).card) (p:=p) (u:=u) (by decide) (by decide) hp (by norm_num; exact gu)
      (by rw [Nat.cast_sub (by omega : 2≤t)]; norm_num; linarith)
      (fun i _ => Ordered.profile_one_le ne i)
      (by simpa only [hsize] using Ordered.profile_step ne)
      (by simpa only [hsize] using Ordered.profile_product ne (Ordered.clique_uniform G))
      (by simpa [profileBlock,block] using force)
    simpa only [hsize,cliqueCount] using raw
  · simp [cliqueCount,not_nonempty_iff_eq_empty.mp nonempty]

/-- Theorem 1 as recovered in Section 1 by setting p=1 and summing degrees. -/
theorem theorem1 {t : ℕ} {u : ℝ} (ht : 3≤t) (hu : (t:ℝ)≤u)
    (edges : (G.edgeFinset.card:ℝ)=realChoose u 2) :
    (cliqueCount G t:ℝ) ≤ realChoose u t := by
  have t3 : (3:ℝ)≤t := by exact_mod_cast ht
  have pos : 0<u := by linarith
  have bpos : 0<u*(u-1) := mul_pos pos (by linarith)
  have twice : (∑ v : V, (G.degree v : ℝ))=2*(G.edgeFinset.card:ℝ) := by
    exact_mod_cast G.sum_degrees_eq_twice_card_edges
  have norm : degreeNorm G 1 = u*(u-1) := by
    simp only [degreeNorm, degreePower,div_one,Real.rpow_one,twice,edges]
    norm_num [realChoose,falling,prod_range_succ,Nat.factorial]
    ring
  have h := theorem3i G ht (p:=1) (by norm_num) (by linarith) bpos norm.le pos (by norm_num)
  simpa only [max_eq_left (realChoose_positive (by linarith : (t:ℝ)-1<u)).le] using h

end CliquePowers
