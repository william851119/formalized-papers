import ConvexHoles.CriticalIslands

namespace ConvexHoles
open Finset
open scoped Classical
noncomputable section

/-- If p lies inside abc, then drawing lines from any q through a, b
and c covers p with a triangle using q and two original vertices. -/
theorem triangle_replacement {a b c p : Space 2} (q : Space 2)
    (ab : 0<planarOrientation a b p) (bc : 0<planarOrientation b c p)
    (ca : 0<planarOrientation c a p) :
    p∈convexHull ℝ ({a,b,q}:Set _) ∨ p∈convexHull ℝ ({b,c,q}:Set _) ∨
      p∈convexHull ℝ ({c,a,q}:Set _) := by
  let h := planarOrientation p q
  have balance : planarOrientation b c p*h a + planarOrientation c a p*h b +
      planarOrientation a b p*h c=0 := by unfold h planarOrientation; ring
  have both : ¬(0<h a ∧ 0<h b ∧ 0<h c) := by
    rintro ⟨ha,hb,hc⟩
    linarith only [balance,mul_pos bc ha,mul_pos ca hb,mul_pos ab hc]
  have neither : ¬(h a<0 ∧ h b<0 ∧ h c<0) := by
    rintro ⟨ha,hb,hc⟩
    linarith only [balance,mul_neg_of_pos_of_neg bc ha,mul_neg_of_pos_of_neg ca hb,
      mul_neg_of_pos_of_neg ab hc]
  have pair : (0≤h a ∧ h b≤0) ∨ (0≤h b ∧ h c≤0) ∨ (0≤h c ∧ h a≤0) := by grind
  have hit (u v : Space 2) (left : 0<planarOrientation u v p) (hu : 0≤h u) (hv : h v≤0) :
      p∈convexHull ℝ ({u,v,q}:Set _) := by
    have back : planarOrientation v q p = -h v := by unfold h planarOrientation; ring
    have forward : planarOrientation q u p=h u := by unfold h planarOrientation; ring
    have sum : planarOrientation u v q=planarOrientation u v p-h v+h u := by unfold h planarOrientation; ring
    exact (mem_triangle_iff_sides (by linarith : 0<planarOrientation u v q)).mpr
      ⟨left.le,by linarith,by linarith⟩
  rcases pair with h₁|h₂|h₃
  · exact Or.inl (hit a b ab h₁.1 h₁.2)
  · exact Or.inr (Or.inl (hit b c bc h₂.1 h₂.2))
  · exact Or.inr (Or.inr (hit c a ca h₃.1 h₃.2))

def outerIn (A B : Finset (Space 2)) :=
  A.filter fun x => x∈(convexHull ℝ (↑(A∪B):Set (Space 2))).extremePoints ℝ

/-- In a critical split, every extreme point on the A side occurs in
every set of vertices witnessing that p lies in the hull of A without p. -/
theorem critical_vertices_subset {A B S : Finset (Space 2)} {p : Space 2}
    (crit : CriticalSplit A B) (dis : Disjoint A B) (nb : ¬ConvexPosition B)
    (pa : p∈A) (sub : S⊆A.erase p) (hull : p∈convexHull ℝ (S:Set _)) :
    outerIn A B⊆S := by
  intro x hx
  obtain ⟨xa,edge⟩ := mem_filter.mp hx
  have xu := mem_union_left B xa
  by_contra omitted
  have px : p≠x := by
    rintro rfl
    apply (extreme_iff_not_in_erase xu).mp edge
    apply convexHull_mono (𝕜:=ℝ) _ hull
    intro y hy
    obtain ⟨ne,inA⟩ := mem_erase.mp (sub hy)
    exact mem_erase.mpr ⟨ne,mem_union_left _ inA⟩
  have eraseB : B.erase x=B := erase_eq_of_notMem (Finset.disjoint_left.mp dis xa)
  have cv := (crit x xu edge).resolve_right (by simpa only [eraseB] using nb)
  have pp := mem_erase.mpr ⟨px,pa⟩
  apply (extreme_iff_not_in_erase pp).mp (cv p pp)
  apply convexHull_mono (𝕜:=ℝ) _ hull
  intro y hy
  obtain ⟨yp,inA⟩ := mem_erase.mp (sub hy)
  exact mem_erase.mpr ⟨yp,mem_erase.mpr ⟨fun eq => omitted (eq ▸ hy),inA⟩⟩

/-- Aichholzer et al., Lemma 19(i). A critical side of size at least five
contains at most two extreme points of the entire split. -/
theorem critical_outer_card {A B : Finset (Space 2)} (gp : GeneralPosition (A∪B))
    (dis : Disjoint A B) (crit : CriticalSplit A B) (size : 5≤A.card)
    (na : ¬ConvexPosition A) (nb : ¬ConvexPosition B) : (outerIn A B).card≤2 := by
  obtain ⟨p,pa,a,ap,b,bp,c,cp,ab,ac,bc,ccw,left,mid,right⟩ :=
    (nonconvex_triangle_iff (generalPosition_subset gp Finset.subset_union_left) (by omega)).mp na
  simp only [tripleSign,decide_eq_true_eq] at ccw left mid right
  let T : Finset (Space 2) := {a,b,c}
  have tcard : T.card=3 := by simp [T,ab,ac,bc]
  have ta : T⊆A.erase p := insert_subset ap (insert_subset bp (singleton_subset_iff.mpr cp))
  have inc : outerIn A B⊆T := by
    apply critical_vertices_subset crit dis nb pa ta
    simpa [T] using (mem_triangle_iff_sides ccw).mpr ⟨left.le,mid.le,right.le⟩
  by_contra! big
  have same : outerIn A B=T := eq_of_subset_of_card_le inc (by omega)
  have extra : ∃q∈A,q∉insert p T := by
    by_contra! all
    have bound := card_le_card (show A⊆insert p T from all)
    have := card_insert_le p T
    omega
  obtain ⟨q,qa,out⟩ := extra
  obtain ⟨qp,qt⟩ : q≠p ∧ q∉T := by simpa only [mem_insert,not_or] using out
  have qap := mem_erase.mpr ⟨qp,qa⟩
  have miss (u v w : Space 2) (wu : w≠u) (wv : w≠v) (wT : w∈T)
      (up : u∈A.erase p) (vp : v∈A.erase p) (h : p∈convexHull ℝ ({u,v,q}:Set _)) : False := by
    have vertices : ({u,v,q}:Finset _)⊆A.erase p :=
      insert_subset up (insert_subset vp (singleton_subset_iff.mpr qap))
    have incl := critical_vertices_subset crit dis nb pa vertices (by simpa using h)
    rw [same] at incl
    have wq : w≠q := fun e => qt (e ▸ wT)
    simpa [wu,wv,wq] using incl wT
  rcases triangle_replacement q left mid right with h|h|h
  · exact miss a b c ac.symm bc.symm (by simp [T]) ap bp h
  · exact miss b c a ab ac (by simp [T]) bp cp h
  · exact miss c a b bc ab.symm (by simp [T]) cp ap h

end
end ConvexHoles
