import ConvexHoles.VerticalWedgeReflection
import ConvexHoles.SortedWedgeIndices

namespace ConvexHoles
open Finset
open scoped Classical
noncomputable section

theorem flipHeight_turn (x y z : Space 2) :
    planarOrientation (flipHeight x) (flipHeight y) (flipHeight z)=planarOrientation y x z := by
  change (y 0-x 0)*(-z 1- -x 1)-(-y 1- -x 1)*(z 0-x 0)=_
  unfold planarOrientation
  ring

namespace ForwardOrder
variable {A : Finset (Space 2)} {c : Space 2} (F : ForwardOrder A c)

/-- The height reflection reverses the true ordering of the left rays.
A ray itself contributes to neither side of its slope rank. -/
theorem flip_ray_rank (i : Fin (forwardRays A c).card) :
    wedgeIndex (A.image flipHeight) (flipHeight c) (flipHeight (F.ray i)) + i.val + 1 = (forwardRays A c).card := by
  let E := F.point.toEmbedding.trans (Function.Embedding.subtype _)
  have eq : (forwardRays A c).filter (fun p=>raySlope c p<raySlope c (F.ray i))=(Ioi i).map E := by
    ext x
    constructor
    · intro hx
      obtain ⟨xr,ord⟩ := mem_filter.mp hx
      let j := F.point.symm ⟨x,xr⟩
      have same : F.ray j=x := congrArg Subtype.val (F.point.apply_symm_apply _)
      exact mem_map.mpr ⟨j,mem_Ioi.mpr (F.descending.lt_iff_gt.mp (show raySlope c (F.ray j)<raySlope c (F.ray i) by rwa [same])),same⟩
    · intro hx
      obtain ⟨j,ij,rfl⟩ := mem_map.mp hx
      exact mem_filter.mpr ⟨(F.point j).property,F.descending (mem_Ioi.mp ij)⟩
  simp only [wedgeIndex,flipHeight_forward,filter_image,flipHeight_slope,neg_lt_neg_iff,
    card_image_of_injective _ flipHeight.injective,eq,card_map,Fin.card_Ioi]
  have hi := i.isLt
  omega

/-- Identification of both actual delimiting vertices in the reflected fan. -/
theorem flip_ray_at (G : ForwardOrder (A.image flipHeight) (flipHeight c))
    (i : Fin (forwardRays A c).card) (j : Fin (forwardRays (A.image flipHeight) (flipHeight c)).card)
    (rank : j.val+i.val+1=(forwardRays A c).card) : G.ray j=flipHeight (F.ray i) := by
  have member : flipHeight (F.ray i)∈forwardRays (A.image flipHeight) (flipHeight c) := by
    rw [flipHeight_forward]
    exact mem_image_of_mem _ (F.point i).property
  let k := G.point.symm ⟨_,member⟩
  have same : G.ray k=flipHeight (F.ray i) := congrArg Subtype.val (G.point.apply_symm_apply _)
  have idx := G.index_ray k
  rw [same] at idx
  have reverse := F.flip_ray_rank i
  have eq : j=k := Fin.ext (by omega)
  simpa only [eq] using same

end ForwardOrder
end
end ConvexHoles
