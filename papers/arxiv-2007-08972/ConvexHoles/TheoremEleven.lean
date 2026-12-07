import ConvexHoles.HortonBound
import ConvexHoles.HortonChart

namespace ConvexHoles
open Finset
open scoped Classical
noncomputable section

/-- Theorem 11. The actual separated-coordinate Horton construction in
dimension d+1 sends every q-good binary set to a (2^d q+1)-hole-free set. -/
theorem theorem_eleven {d m q : ℕ} (qp : 0<q) {Y : Finset (BinaryPoint (d+1) m)}
    (good : IsGood Y q) :
    HoleFree (Y.image (hortonPoint d m)) (2^d*q+1) :=
  holeFree_of_hortonLift qp good (hortonPoint d m) (chartInside d m)
    (weighted_horton_lift d m) (fun _ _ h => h)

/-- Geometric and binary configurations in Theorem 11 have identical size. -/
theorem hortonPoint_image_card {d m : ℕ} (Y : Finset (BinaryPoint (d+1) m)) :
    (Y.image (hortonPoint d m)).card=Y.card :=
  card_image_of_injective _ (hortonPoint_injective d m)

end
end ConvexHoles
