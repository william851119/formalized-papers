import EdgeInducibility.PathTree
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Analysis.MeanInequalities

namespace EdgeInducibility
open Finset SimpleGraph Real
open scoped Classical
noncomputable section
variable {W : Type*} [Fintype W]

private theorem path_product_bound {k n : ℕ} (hk : 0<k) (z : Fin k→ℕ) (bound : ∑i,z i≤n) :
    ((∏i,z i:ℕ):ℝ)≤((n:ℝ)/k)^k := by
  have kp : 0<(k:ℝ) := by exact_mod_cast hk
  have h := Real.geom_mean_le_arith_mean univ (fun _:Fin k=>(1:ℝ)) (fun i=>(z i:ℝ))
    (by simp) (by simpa using kp) (by simp)
  simp only [Real.rpow_one,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,one_mul] at h
  have ub : (∑i,(z i:ℝ))/(k:ℝ)≤n/k := div_le_div_of_nonneg_right (by exact_mod_cast bound) kp.le
  have non : 0≤∏i,(z i:ℝ) := prod_nonneg (by intros; positivity)
  have raised := pow_le_pow_left₀ (rpow_nonneg non _) (h.trans ub) k
  rw [←Real.rpow_natCast,←Real.rpow_mul non,inv_mul_cancel₀ kp.ne',Real.rpow_one] at raised
  exact_mod_cast raised

/-- The ordinary induced-path estimate used in the remark after Theorem 4.12.
Continuation sets at different positive positions are disjoint because a
future vertex cannot be adjacent to a previously passed vertex. -/
theorem labelled_path_upper (m : ℕ) (hm : 0<m) (H : SimpleGraph W) :
    (labelled (pathGraph (m+1)) H:ℝ) ≤ (Fintype.card W:ℝ)*((Fintype.card W:ℝ)/m)^m := by
  let E := pathGraph (m+1) ↪g H
  rcases isEmpty_or_nonempty E with empty|nonempty
  · have e : labelled (pathGraph (m+1)) H=0 := Fintype.card_eq_zero
    rw [e,Nat.cast_zero]; positivity
  let value (e:E) (i:Fin (m+1)) := e i
  obtain ⟨x,size⟩ := PathTree.profile value (fun e f eq=>RelEmbedding.ext (congrFun eq))
  let C (i:Fin m) := PathTree.children value x i.succ
  have dis (i j : Fin m) (lt : i<j) : Disjoint (C i) (C j) := by
    apply Finset.disjoint_left.mpr
    intro w hi hj
    obtain ⟨g,hg,gw⟩ := mem_image.mp hi
    obtain ⟨h,hh,hw⟩ := mem_image.mp hj
    have xg : g i.castSucc=x i.castSucc := (mem_filter.mp hg).2 i.castSucc (by simp)
    have xh : h i.castSucc=x i.castSucc := (mem_filter.mp hh).2 i.castSucc (by change i.val<j.val+1; exact Nat.lt_trans lt (Nat.lt_succ_self _))
    have near : H.Adj (x i.castSucc) w := by
      rw [←xg,←gw]
      exact g.map_rel_iff.mpr (pathGraph_adj.mpr (Or.inl rfl))
    rw [←xh,←hw] at near
    have impossible := pathGraph_adj.mp (h.map_rel_iff.mp near)
    simp only [Fin.val_castSucc,Fin.val_succ] at impossible
    exact (by have := lt; omega)
  have pairwise : ((univ : Finset (Fin m)) : Set (Fin m)).PairwiseDisjoint C := by
    intro i _ j _ ne
    rcases lt_or_gt_of_ne ne with lt|lt
    · exact dis i j lt
    · exact (dis j i lt).symm
  have total : ∑i,(C i).card≤Fintype.card W := by
    rw [←card_biUnion pairwise]
    exact card_le_univ _
  have rest := path_product_bound hm _ total
  have first := card_le_univ (PathTree.children value x 0)
  rw [Fin.prod_univ_succ] at size
  have upper : (labelled (pathGraph (m+1)) H:ℝ)≤
      ((PathTree.children value x 0).card:ℝ)*((∏i,(C i).card:ℕ):ℝ) := by exact_mod_cast size
  exact upper.trans (mul_le_mul (by exact_mod_cast first) rest (by positivity) (by positivity))

end
end EdgeInducibility
