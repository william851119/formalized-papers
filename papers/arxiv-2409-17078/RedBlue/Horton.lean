import RedBlue.HortonCount

namespace RedBlue
open ConvexHoles Finset
open scoped Classical
noncomputable section

private theorem top_split {N : ℕ} {H : Fin N → Point} (horton : PlanarHorton H) (size : 2<N) :
    StrictMono (fun i => H i 0) ∧ HortonHalves (H ∘ evenPosition) (H ∘ oddPosition) := by
  cases horton with
  | small _ small _ => omega
  | split _ _ ordered _ _ halves => exact ⟨ordered,halves⟩

/-- The even- and odd-indexed families have equal size when the two color
classes each have size n. -/
theorem horton_split_pair {n : ℕ} {R B : Finset Point} (H : Fin (2*n) → Point)
    (horton : PlanarHorton H) (big : 2<2*n) (cover : R∪B=univ.image H) :
    Nonempty (HortonPair n R B) := by
  obtain ⟨ord,halves⟩ := top_split horton big
  let E : Fin n → Fin ((2*n+1)/2) := Fin.cast (by omega)
  let O : Fin n → Fin ((2*n)/2) := Fin.cast (by omega)
  let e (i : Fin n) : Fin (2*n) := evenPosition (E i)
  let o (i : Fin n) : Fin (2*n) := oddPosition (O i)
  have ei (i : Fin n) : (e i).val=2*i.val := rfl
  have oi (i : Fin n) : (o i).val=2*i.val+1 := rfl
  have inj : Function.Injective H := fun _ _ h => ord.injective (congrArg (fun p : Point => p 0) h)
  refine ⟨⟨H ∘ e,H ∘ o,?_,?_,?_,?_,?_⟩⟩
  · intro x y h
    have eq := congrArg Fin.val (inj h)
    simp only [ei] at eq
    exact Fin.ext (by omega)
  · intro x y h
    have eq := congrArg Fin.val (inj h)
    simp only [oi] at eq
    exact Fin.ext (by omega)
  · intro x y h
    have eq := congrArg Fin.val (inj h)
    simp only [ei,oi] at eq
    omega
  · rw [cover]
    ext x
    constructor
    · intro h
      obtain ⟨i,_,rfl⟩ := mem_image.mp h
      let j : Fin n := ⟨i.val/2,by have := i.isLt; omega⟩
      by_cases even : i.val%2=0
      · apply mem_union_left _ (mem_image.mpr ⟨j,mem_univ _,?_⟩)
        apply congrArg H
        apply Fin.ext
        change 2*(i.val/2)=i.val
        omega
      · apply mem_union_right _ (mem_image.mpr ⟨j,mem_univ _,?_⟩)
        apply congrArg H
        apply Fin.ext
        change 2*(i.val/2)+1=i.val
        omega
    · intro h
      rcases mem_union.mp h with x|x
      · obtain ⟨i,_,rfl⟩ := mem_image.mp x
        exact mem_image_of_mem H (mem_univ (e i))
      · obtain ⟨i,_,rfl⟩ := mem_image.mp x
        exact mem_image_of_mem H (mem_univ (o i))
  · rcases halves with normal|reverse
    · exact Or.inl ⟨fun i j h k => normal.1 (E i) (E j) h (O k),
        fun i j h k => normal.2 (O i) (O j) h (E k)⟩
    · exact Or.inr ⟨fun i j h k => reverse.1 (O i) (O j) h (E k),
        fun i j h k => reverse.2 (E i) (E j) h (O k)⟩

/-- Section 3. Every balanced red-blue coloring of a 2n-point planar Horton
set gives at least n²/32 empty red-red-blue triangles for n ≥ 8. -/
theorem horton_quadratic {n : ℕ} (big : 8≤n) (H : Fin (2*n) → Point) (horton : PlanarHorton H)
    (R B : Finset Point) (dis : Disjoint R B) (cover : R∪B=univ.image H) (red : R.card=n) :
    n^2 ≤ 32*(triangles R B Set.univ).card := by
  obtain ⟨P⟩ := horton_split_pair H horton (by omega) cover
  cases n with
  | zero => omega
  | succ n =>
    have count := (P.halves_card (C:=R) subset_union_left).trans red
    by_cases left : n+1 ≤ 2*(HortonPair.indices P.X R).card
    · exact P.count_from_red_half dis red big left
    · apply P.swap.count_from_red_half dis red big
      change n+1 ≤ 2*(HortonPair.indices P.Y R).card
      omega

end
end RedBlue
