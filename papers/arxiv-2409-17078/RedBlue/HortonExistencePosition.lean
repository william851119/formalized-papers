import RedBlue.HortonGeometry

namespace RedBlue
open ConvexHoles Finset
open scoped Classical
noncomputable section

private def Noncollinear (V : Finset Point) : Prop :=
  ∀ a∈V, ∀ b∈V, ∀ c∈V, a≠b → a≠c → b≠c → planarOrientation a b c≠0

private theorem position_of_triples {V : Finset Point} (tri : Noncollinear V) :
    GeneralPosition V := by
  intro L dim
  by_contra! large
  by_cases zero : Module.finrank ℝ L.direction=0
  · obtain ⟨a,ha,b,hb,ab⟩ := one_lt_card.mp (by omega : 1 < (V.filter (·∈L)).card)
    let v : L.direction := ⟨b-a,L.vsub_mem_direction (mem_filter.mp hb).2 (mem_filter.mp ha).2⟩
    haveI : Subsingleton L.direction := (Module.finrank_zero_iff (R:=ℝ)).mp zero
    have eq : b-a=0 := congrArg Subtype.val (Subsingleton.elim v 0)
    exact ab (sub_eq_zero.mp eq).symm
  · have rank : Module.finrank ℝ L.direction=1 := by omega
    obtain ⟨a,ha,b,hb,c,hc,ab,ac,bc⟩ := two_lt_card.mp (by omega : 2 < (V.filter (·∈L)).card)
    let u : L.direction := ⟨b-a,L.vsub_mem_direction (mem_filter.mp hb).2 (mem_filter.mp ha).2⟩
    let v : L.direction := ⟨c-a,L.vsub_mem_direction (mem_filter.mp hc).2 (mem_filter.mp ha).2⟩
    have nz : u≠0 := fun h => ab (sub_eq_zero.mp (congrArg Subtype.val h)).symm
    obtain ⟨r,eq⟩ := exists_smul_eq_of_finrank_eq_one rank nz v
    have coords (j : Fin 2) := congrArg (fun y : L.direction => y.val j) eq
    have h0 : r*(b 0-a 0)=c 0-a 0 := coords 0
    have h1 : r*(b 1-a 1)=c 1-a 1 := coords 1
    apply tri a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 c (mem_filter.mp hc).1 ab ac bc
    unfold planarOrientation
    rw [←h0,←h1]; ring

theorem even_or_odd_position {n : ℕ} (i : Fin n) :
    (∃ j : Fin ((n+1)/2), i=evenPosition j) ∨ (∃ j : Fin (n/2), i=oddPosition j) := by
  have lim := i.isLt
  by_cases even : i.val%2=0
  · exact Or.inl ⟨⟨i.val/2,by omega⟩,Fin.ext (by change i.val=2*(i.val/2); omega)⟩
  · exact Or.inr ⟨⟨i.val/2,by omega⟩,Fin.ext (by change i.val=2*(i.val/2)+1; omega)⟩

private theorem mixed_nonzero {m n : ℕ} {X : Fin m→Point} {Y : Fin n→Point}
    (sep : HortonHalves X Y) {a b c : Point} (ha : a∈univ.image X)
    (hb : b∈univ.image X) (hc : c∈univ.image Y) (ab : a≠b) : planarOrientation a b c≠0 := by
  obtain ⟨i,_,rfl⟩ := mem_image.mp ha
  obtain ⟨j,_,rfl⟩ := mem_image.mp hb
  obtain ⟨k,_,rfl⟩ := mem_image.mp hc
  obtain ⟨s,side,_⟩ := sep.sign
  intro vanish
  rcases lt_or_gt_of_ne (fun eq : i=j => ab (congrArg X eq)) with ij|ji
  · have bad := side i j ij k
    simp [vanish] at bad
  · have bad := side j i ji k
    rw [orientation_cyclic (X j) (X i) (Y k),orientation_swap (X i) (X j) (Y k),vanish] at bad
    simp at bad

private theorem noncollinear_halves {m n : ℕ} {X : Fin m→Point} {Y : Fin n→Point}
    (sep : HortonHalves X Y) (gx : Noncollinear (univ.image X)) (gy : Noncollinear (univ.image Y)) :
    Noncollinear (univ.image X∪univ.image Y) := by
  intro a ha b hb c hc ab ac bc
  rcases mem_union.mp ha with ax|ay <;> rcases mem_union.mp hb with bx|by_ <;>
    rcases mem_union.mp hc with cx|cy
  · exact gx a ax b bx c cx ab ac bc
  · exact mixed_nonzero sep ax bx cy ab
  · rw [←orientation_cyclic c a b]; exact mixed_nonzero sep cx ax by_ ac.symm
  · rw [orientation_cyclic]; exact mixed_nonzero sep.swap by_ cy ax bc
  · rw [orientation_cyclic]; exact mixed_nonzero sep bx cx ay bc
  · rw [←orientation_cyclic c a b]; exact mixed_nonzero sep.swap cy ay bx ac.symm
  · exact mixed_nonzero sep.swap ay by_ cx ab
  · exact gy a ay b by_ c cy ab ac bc

theorem horton_image_split {n : ℕ} (H : Fin n → Point) :
    univ.image H=univ.image (H ∘ evenPosition) ∪ univ.image (H ∘ oddPosition) := by
  ext x
  constructor
  · intro h
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    rcases even_or_odd_position i with ⟨j,rfl⟩|⟨j,rfl⟩
    · exact mem_union_left _ (mem_image_of_mem _ (mem_univ j))
    · exact mem_union_right _ (mem_image_of_mem _ (mem_univ j))
  · intro h
    rcases mem_union.mp h with l|r
    · obtain ⟨i,_,rfl⟩ := mem_image.mp l
      exact mem_image_of_mem H (mem_univ (evenPosition i))
    · obtain ⟨i,_,rfl⟩ := mem_image.mp r
      exact mem_image_of_mem H (mem_univ (oddPosition i))

/-- Recursive vertical separation already puts a planar Horton set in general position. -/
theorem horton_generalPosition {n : ℕ} {H : Fin n → Point} (horton : PlanarHorton H) :
    GeneralPosition (univ.image H) := by
  apply position_of_triples
  induction horton with
  | small H small ordered =>
    intro a ha b hb c hc ab ac bc
    have sub : ({a,b,c}:Finset _)⊆univ.image H := insert_subset ha (insert_subset hb (singleton_subset_iff.mpr hc))
    have bound := (card_le_card sub).trans (card_image_le.trans (by simpa using small : (univ : Finset _).card≤2))
    simp [ab,ac,bc] at bound
  | split H big ord he ho sep ie io =>
    rw [horton_image_split H]
    exact noncollinear_halves sep ie io

end
end RedBlue
