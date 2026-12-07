import ConvexHoles.Basic
import ConvexHoles.HortonSelection

namespace ConvexHoles
open Finset
open scoped Classical
noncomputable section

/-- Theorem 11 for a separated chart satisfying the projected lift of Lemma 8. -/
theorem holeFree_of_hortonLift {d m q : ℕ} (qp : 0<q) {Y : Finset (BinaryPoint (d+1) m)}
    (good : IsGood Y q) (P : BinaryPoint (d+1) m → Space (d+1))
    (Inside : ℕ → BinaryPoint (d+1) m → Finset (BinaryPoint (d+1) m) → Prop)
    (chart : HortonLift Inside)
    (top : ∀ y U, Inside d y U → P y∈convInterior (P '' (U : Set (BinaryPoint (d+1) m)))) :
    HoleFree (Y.image P) (2^d*q+1) := by
  intro A sub size
  let U := Y.filter (fun x => P x∈A)
  have same : U.image P=A := by
    ext z
    constructor
    · intro h
      obtain ⟨x,hx,rfl⟩ := mem_image.mp h
      exact (mem_filter.mp hx).2
    · intro h
      obtain ⟨x,hx,rfl⟩ := mem_image.mp (sub h)
      exact mem_image.mpr ⟨x,mem_filter.mpr ⟨hx,h⟩,rfl⟩
  have count := card_image_le (s:=U) (f:=P)
  rw [same,size] at count
  obtain ⟨y,hy,inside⟩ := good_interior qp good (filter_subset ..) (show 2^d*q<U.card by omega) chart
  refine ⟨P y,mem_image.mpr ⟨y,hy,rfl⟩,?_⟩
  rw [←same,coe_image]
  exact top y U inside

end
end ConvexHoles
