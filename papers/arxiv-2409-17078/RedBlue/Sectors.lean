import RedBlue.RadialEdges

namespace RedBlue
open ConvexHoles Finset Set
open scoped Classical
noncomputable section

/-- Fix a blue apex. The next ray after a red point either gives an empty
red-red-blue triangle or is charged to a blue point. The last ray is
charged to the apex. The charges in each class are injective. -/
theorem blue_pivot_bound {R B : Finset Point} {C : Set Point} {b : Point}
    (dis : Disjoint R B) (gp : GeneralPosition (R∪B)) (conv : Convex ℝ C)
    (hb : b∈inRegion B C) :
    (inRegion R C).card ≤ (incident R B C b).card + (inRegion B C).card := by
  let S := inRegion (R∪B) C
  let D := S.erase b
  have bb := (mem_filter.mp hb).1
  have bc := (mem_filter.mp hb).2
  have bs : b∈S := mem_filter.mpr ⟨mem_union_right _ bb,bc⟩
  have br : b∉R := fun hr => Finset.disjoint_left.mp dis hr bb
  obtain ⟨P⟩ := exists_radial_path (generalPosition_subset gp (filter_subset ..)) bs
  let I := (range D.card).filter (fun i => P.point i ∈ R)
  let A := I.filter (fun i => P.point (i+1) ∈ R)
  let F := I.filter (fun i => P.point (i+1) ∉ R)
  have size : I.card = (inRegion R C).card := by
    have all : I.image P.point = inRegion R C := by
      ext x
      constructor
      · intro h
        obtain ⟨i,hi,rfl⟩ := mem_image.mp h
        obtain ⟨ir,red⟩ := mem_filter.mp hi
        exact mem_filter.mpr ⟨red,(mem_filter.mp (mem_erase.mp (P.point_in (mem_range.mp ir))).2).2⟩
      · intro h
        obtain ⟨red,xc⟩ := mem_filter.mp h
        have xd : x∈D := mem_erase.mpr ⟨fun e => br (e ▸ red),mem_filter.mpr ⟨mem_union_left _ red,xc⟩⟩
        obtain ⟨i,hi,eq⟩ := P.point_surjective xd
        exact mem_image.mpr ⟨i,mem_filter.mpr ⟨hi,eq ▸ red⟩,eq⟩
    rw [←all]
    exact (card_image_of_injOn (fun i hi j hj eq =>
      P.point_injective (mem_range.mp (mem_filter.mp hi).1) (mem_range.mp (mem_filter.mp hj).1) eq)).symm
  have fcount : F.card ≤ (inRegion B C).card := by
    apply card_le_card_of_injOn (fun (i : ℕ) => P.point (i+1))
    · intro i hi
      obtain ⟨old,notR⟩ := mem_filter.mp hi
      by_cases h : i+1 < D.card
      · have z := mem_filter.mp (mem_erase.mp (P.point_in h)).2
        exact mem_filter.mpr ⟨(mem_union.mp z.1).resolve_left notR,z.2⟩
      · change P.point (i+1)∈inRegion B C
        rw [show P.point (i+1)=b by exact dif_neg h]
        exact hb
    · intro i hi j hj eq
      exact P.successor_injective (mem_range.mp (mem_filter.mp (mem_filter.mp hi).1).1)
        (mem_range.mp (mem_filter.mp (mem_filter.mp hj).1).1) eq
  have valid {i : ℕ} (hi : i∈A) : i+1<D.card := by
    by_contra! no
    have eq : P.point (i+1)=b := dif_neg (not_lt.mpr no)
    exact br (eq ▸ (mem_filter.mp hi).2)
  have acount : A.card ≤ (incident R B C b).card := by
    apply card_le_card_of_injOn P.edge
    · intro i hi
      have h := valid hi
      have h' : i<D.card := by omega
      let x := P.point i
      let y := P.point (i+1)
      have xs := (mem_erase.mp (P.point_in h')).2
      have ys := (mem_erase.mp (P.point_in h)).2
      have xy : x≠y := fun eq => (Nat.ne_of_lt (Nat.lt_succ_self i)) (P.point_injective h' h eq)
      have incl : ({b,x,y}:Set Point)⊆C := by
        intro z hz
        rcases hz with rfl|rfl|rfl
        · exact bc
        · exact (mem_filter.mp xs).2
        · exact (mem_filter.mp ys).2
      have clean := clean_of_convex_restriction conv (A:=P.edge i) (by simpa [RadialPath.edge,x,y] using incl)
        (P.edge_clean h)
      exact mem_filter.mpr ⟨triangle_of_colors dis bb (mem_filter.mp (mem_filter.mp hi).1).2
        (mem_filter.mp hi).2 xy incl clean,by simp [RadialPath.edge]⟩
    · intro i hi j hj eq
      exact P.edge_injective (valid hi) (valid hj) eq
  have sum : A.card + F.card = I.card := card_filter_add_card_filter_not ..
  omega

end
end RedBlue
