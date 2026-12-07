import RedBlue.RadialEdges

namespace RedBlue
open Finset Set ConvexHoles
open scoped Classical
noncomputable section

private theorem lower_area {S : Finset Point} (gp : GeneralPosition S) {a b q x : Point}
    (ha : a∈S) (hb : b∈S) (hq : q∈S) (hx : x∈S) (ab : a≠b) (aq : a≠q) (bq : b≠q)
    (xa : x≠a) (xb : x≠b) (xq : x≠q)
    (hull : x∈convexHull ℝ ({a,b,q}:Set Point)) :
    |planarOrientation a b x| < |planarOrientation a b q| := by
  have posCase {a b : Point} (ha : a∈S) (hb : b∈S) (bq : b≠q) (aq : a≠q)
      (xa : x≠a) (xb : x≠b) (pos : 0<planarOrientation a b q)
      (hull : x∈convexHull ℝ ({a,b,q}:Set Point)) :
      |planarOrientation a b x| < |planarOrientation a b q| := by
    have sides := (mem_triangle_iff_sides pos).mp hull
    have h₁ := orientation_nonzero gp hb hq hx bq xb.symm xq.symm
    have h₂ := orientation_nonzero gp hq ha hx aq.symm xq.symm xa.symm
    have identity : planarOrientation a b x + planarOrientation b q x + planarOrientation q a x =
        planarOrientation a b q := by unfold planarOrientation; ring
    rw [abs_of_nonneg sides.1,abs_of_pos pos]
    linarith [lt_of_le_of_ne sides.2.1 h₁.symm,lt_of_le_of_ne sides.2.2 h₂.symm]
  have swap (p : Point) : planarOrientation b a p = -planarOrientation a b p := by
    unfold planarOrientation; ring
  rcases lt_or_gt_of_ne (orientation_nonzero gp ha hb hq ab aq bq) with neg|pos
  · have p : 0<planarOrientation b a q := by rw [swap]; linarith
    have same : ({b,a,q}:Set Point)={a,b,q} := Set.insert_comm ..
    have result := posCase hb ha aq bq xb xa p (same ▸ hull)
    simpa only [swap,abs_neg] using result
  · exact posCase ha hb bq aq xa xb pos hull

/-- A point nearest to the line of two prescribed input points spans an
empty triangle with them. The absolute doubled area has the same ordering
as the distance to the fixed line. -/
theorem empty_triangle_through_pair {S : Finset Point} (gp : GeneralPosition S)
    (size : 3≤S.card) {a b : Point} (ha : a∈S) (hb : b∈S) (ab : a≠b) :
    ∃ q∈S, q≠a ∧ q≠b ∧ CleanIn S {a,b,q} := by
  let U := (S.erase a).erase b
  have bs : b ∈ S.erase a := mem_erase.mpr ⟨ab.symm,hb⟩
  have n : U.Nonempty := by
    apply card_pos.mp
    change 0<((S.erase a).erase b).card
    rw [card_erase_of_mem bs,card_erase_of_mem ha]
    omega
  obtain ⟨q,hq,minimal⟩ := exists_min_image U (fun x => |planarOrientation a b x|) n
  obtain ⟨qb,qs⟩ := mem_erase.mp hq
  obtain ⟨qa,mem⟩ := mem_erase.mp qs
  refine ⟨q,mem,qa,qb,?_⟩
  intro x hx hull
  by_contra no
  have separate : x≠a ∧ x≠b ∧ x≠q := by simpa using no
  have inU : x∈U := mem_erase.mpr ⟨separate.2.1,mem_erase.mpr ⟨separate.1,hx⟩⟩
  exact (lower_area gp ha hb mem hx ab qa.symm qb.symm separate.1 separate.2.1 separate.2.2
    (by simpa using hull)).not_ge (minimal x inU)

theorem mixed_triangle_through_pair {R B : Finset Point} (dis : Disjoint R B)
    (gp : GeneralPosition (R∪B)) (size : 3≤(R∪B).card) {r b : Point} (hr : r∈R) (hb : b∈B) :
    ∃ A∈triangles R B univ ∪ triangles B R univ, r∈A ∧ b∈A := by
  have rb : r≠b := fun eq => Finset.disjoint_left.mp dis hr (eq ▸ hb)
  obtain ⟨q,hq,qr,qb,clean⟩ := empty_triangle_through_pair gp size
    (mem_union_left B hr) (mem_union_right R hb) rb
  rcases mem_union.mp hq with red|blue
  · have same : ({r,b,q}:Finset Point)={b,r,q} := Finset.insert_comm ..
    refine ⟨{b,r,q},mem_union_left _ (triangle_of_colors dis hb hr red qr.symm (Set.subset_univ _) (same ▸ clean)),by simp⟩
  · have clean' : CleanIn (B∪R) {r,b,q} := Finset.union_comm R B ▸ clean
    refine ⟨{r,b,q},mem_union_right _ (triangle_of_colors dis.symm hr hb blue qb.symm (Set.subset_univ _) clean'),by simp⟩

/-- Counting all bichromatic pairs gives the quadratic lower bound for
the combined number of the two mixed triangle types. -/
theorem mixed_triangle_lower {R B : Finset Point} (dis : Disjoint R B)
    (gp : GeneralPosition (R∪B)) (size : 3≤(R∪B).card) :
    R.card * B.card ≤ 2*((triangles R B univ).card + (triangles B R univ).card) := by
  let T := triangles R B univ ∪ triangles B R univ
  let pairs (A : Finset Point) := (A∩R) ×ˢ (A∩B)
  have cov : R ×ˢ B ⊆ T.biUnion pairs := by
    intro p hp
    obtain ⟨red,blue⟩ := mem_product.mp hp
    obtain ⟨A,ha,r,b⟩ := mixed_triangle_through_pair dis gp size red blue
    exact mem_biUnion.mpr ⟨A,ha,mem_product.mpr ⟨Finset.mem_inter.mpr ⟨r,red⟩,Finset.mem_inter.mpr ⟨b,blue⟩⟩⟩
  have two {A} (h : A∈T) : (pairs A).card=2 := by
    change ((A∩R) ×ˢ (A∩B)).card=2
    rw [card_product]
    rcases mem_union.mp h with a|a <;>
      obtain ⟨_,_,u,v,_⟩ := mem_triangles.mp a <;> rw [u,v]
  calc
    R.card*B.card = (R×ˢB).card := by rw [card_product]
    _ ≤ (T.biUnion pairs).card := card_le_card cov
    _ ≤ ∑ A∈T,(pairs A).card := card_biUnion_le
    _ = T.card*2 := by rw [sum_congr rfl (fun i hi => two hi)]; simp
    _ ≤ _ := by have := card_union_le (triangles R B univ) (triangles B R univ); dsimp only [T]; omega

end
end RedBlue
