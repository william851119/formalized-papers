import RedBlue.HortonGeometry
import RedBlue.RadialEdges

namespace RedBlue
open ConvexHoles Finset
open scoped Classical
noncomputable section

/-- The ordered halves of a balanced Horton set of total size 2n. -/
structure HortonPair (n : ℕ) (R B : Finset Point) where
  X : Fin n → Point
  Y : Fin n → Point
  injX : Function.Injective X
  injY : Function.Injective Y
  apart : ∀ i j, X i ≠ Y j
  cover : R ∪ B = univ.image X ∪ univ.image Y
  halves : HortonHalves X Y

namespace HortonPair

def swap {n : ℕ} {R B : Finset Point} (P : HortonPair n R B) : HortonPair n R B where
  X := P.Y
  Y := P.X
  injX := P.injY
  injY := P.injX
  apart i j := (P.apart j i).symm
  cover := P.cover.trans (union_comm ..)
  halves := P.halves.swap

def indices {n : ℕ} (X : Fin n → Point) (C : Finset Point) := univ.filter fun i => X i ∈ C

theorem halves_card {n : ℕ} {R B C : Finset Point} (P : HortonPair n R B) (S : C ⊆ R∪B) :
    (indices P.X C).card + (indices P.Y C).card = C.card := by
  have dis : Disjoint ((indices P.X C).image P.X) ((indices P.Y C).image P.Y) := by
    apply disjoint_left.mpr
    intro _ l r
    obtain ⟨i,_,rfl⟩ := mem_image.mp l
    obtain ⟨j,_,eq⟩ := mem_image.mp r
    exact P.apart i j eq.symm
  have eq : (indices P.X C).image P.X ∪ (indices P.Y C).image P.Y=C := by
    ext q
    constructor
    · intro h
      rcases mem_union.mp h with l|r <;>
        first | obtain ⟨i,hi,rfl⟩ := mem_image.mp l; exact (mem_filter.mp hi).2
              | obtain ⟨i,hi,rfl⟩ := mem_image.mp r; exact (mem_filter.mp hi).2
    · intro h
      have p := S h
      rw [P.cover] at p
      rcases mem_union.mp p with l|r
      · obtain ⟨i,_,rfl⟩ := mem_image.mp l
        exact mem_union_left _ (mem_image_of_mem P.X (mem_filter.mpr ⟨mem_univ _,h⟩))
      · obtain ⟨i,_,rfl⟩ := mem_image.mp r
        exact mem_union_right _ (mem_image_of_mem P.Y (mem_filter.mpr ⟨mem_univ _,h⟩))
  have cards := congrArg Finset.card eq
  rwa [card_union_of_disjoint dis,card_image_of_injective _ P.injX,card_image_of_injective _ P.injY] at cards

variable {n : ℕ} {R B : Finset Point} (P : HortonPair (n+1) R B)

def edgeTriangle (z : Fin n × Fin (n+1)) : Finset Point :=
  {P.X z.1.castSucc, P.X z.1.succ, P.Y z.2}

theorem edgeTriangle_injective : Function.Injective P.edgeTriangle := by
  intro z w eq
  have first (a b : Fin n × Fin (n+1)) (same : P.edgeTriangle a=P.edgeTriangle b) :
      b.1.val≤a.1.val := by
    have mem : P.X a.1.castSucc ∈ P.edgeTriangle b := same ▸ (mem_insert_self ..)
    simp only [edgeTriangle,mem_insert,mem_singleton] at mem
    rcases mem with l|r|y
    · exact (Fin.ext_iff.mp (P.injX l)).ge
    · have := Fin.ext_iff.mp (P.injX r)
      change a.1.val=b.1.val+1 at this
      omega
    · exact (P.apart _ _ y).elim
  have mem : P.Y z.2∈P.edgeTriangle w := eq ▸ (by simp [edgeTriangle])
  simp only [edgeTriangle,mem_insert,mem_singleton] at mem
  exact Prod.ext (Fin.ext (le_antisymm (first w z eq.symm) (first z w eq)))
    (P.injY ((mem.resolve_left (P.apart _ _).symm).resolve_left (P.apart _ _).symm))

theorem edgeTriangle_mem (dis : Disjoint R B) (i : Fin n) (j : Fin (n+1))
    (rightRed : P.X i.succ∈R)
    (colors : (P.X i.castSucc∈R ∧ P.Y j∈B) ∨ (P.X i.castSucc∈B ∧ P.Y j∈R)) :
    P.edgeTriangle (i,j) ∈ triangles R B Set.univ := by
  have clean := consecutive_horton_clean P.halves i.castSucc i.succ rfl j
  rw [←P.cover] at clean
  rcases colors with ⟨xr,yb⟩|⟨xb,yr⟩
  · have xy : P.X i.castSucc≠P.X i.succ := fun eq => Fin.castSucc_lt_succ.ne (P.injX eq)
    have eq : {P.X i.castSucc,P.X i.succ,P.Y j} = ({P.Y j,P.X i.castSucc,P.X i.succ}:Finset Point) := by
      ext; simp only [mem_insert,mem_singleton]; tauto
    change {_,_,_}∈_
    rw [eq] at clean ⊢
    exact triangle_of_colors dis yb xr rightRed xy (Set.subset_univ _) clean
  · exact triangle_of_colors dis xb rightRed yr (P.apart _ _) (Set.subset_univ _) clean

end HortonPair
end
end RedBlue
