import ConvexHoles.SignatureFourteen

namespace ConvexHoles
open Finset

abbrev SevenSigns := Fin 7 → Fin 7 → Fin 7 → Bool

def InsideFour (t : SevenSigns) (a b c d p : Fin 7) : Prop :=
  t a b p = true ∧ t b c p = true ∧ t c d p = true ∧ t d a p = true

def InEitherTriangle (t : SevenSigns) (p a b c : Fin 7) : Prop :=
  InTriangleCertificate t p a b c ∨ InTriangleCertificate t p c b a

/-- Orientation information from the truncated six-point island and Observation 6.
The seventh point lies outside the wedge and precedes its third B point. -/
structure TripleWedgeSigns (t : SevenSigns) (c u v x y z s : Fin 7) : Prop where
  wedge : t c u v = true ∧ t c u x = true ∧ t c x v = true ∧
    t c u y = true ∧ t c y v = true ∧ t c u z = true ∧ t c z v = true ∧
    ¬(t c u s = true ∧ t c s v = true)
  firstY : InEitherTriangle t x u y v
  firstZ : InEitherTriangle t x u z v
  sector : ∀ a b k d e f p : Fin 7,
    ({a,b,k,d,e,f} : Finset _) = {c,u,v,x,y,z} →
    t a b k = true → t a b d = true → t a k d = true → t b k d = true →
    t a b p = true → t a d p = true → t k d p = true →
    InsideFour t a b k d e ∨ InsideFour t a b k d f

end ConvexHoles
