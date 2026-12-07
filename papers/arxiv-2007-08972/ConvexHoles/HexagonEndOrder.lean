import ConvexHoles.HexagonAreaSigns
import ConvexHoles.SignatureConvexity

namespace ConvexHoles.Hexagon
open scoped Classical
noncomputable section

private abbrev Signs := Fin 9 → Fin 9 → Fin 9 → Bool

def SectorSigns {ι : Type*} (t : ι→ι→ι→Bool) (a b c x : ι) : Prop :=
  t a b x=true ∧ t a c x=true ∧ t b c x=true

/-- The labels are d,u,v,w,p,q,x,y and one point of the second sector.
Here p,q are the two successive apexes and x,y the outer points of the
first sector. -/
structure EndOrientations (t : Signs) : Prop where
  outer : t 1 2 3=true ∧ t 0 1 2=true ∧ t 1 2 5=true ∧ t 2 3 4=true
  inner : t 1 2 4=true ∧ t 2 0 4=true ∧ t 0 2 5=true ∧ t 2 3 5=true
  first : SectorSigns t 2 4 1 6 ∧ SectorSigns t 2 4 1 7
  outside : ¬SectorSigns t 3 5 2 6
  next : SectorSigns t 3 5 2 8
  extreme : ¬InTriangleCertificate t 8 6 5 2

/-- If the next sector's point is the third point past uv, the two
distinct supporting triples and extremality of y determine the side of vq. -/
theorem end_order_shared_support {V : Finset (Space 2)} (gp : GeneralPosition V) (P : Fin 9 ↪ ↥V)
    (h : EndOrientations (extendSigns (RealSigns P)))
    (third : extendSigns (RealSigns P) 2 1 8=true)
    (apart : ¬SectorSigns (extendSigns (RealSigns P)) 2 4 1 8)
    (different : (extendSigns (RealSigns P) 2 3 6=true ∨ extendSigns (RealSigns P) 2 3 7=true ∨
      extendSigns (RealSigns P) 2 3 8=true))
    (yOuter : ¬InTriangleCertificate (extendSigns (RealSigns P)) 7 8 2 1) :
    RealSigns P 2 5 6=true := by
  have r₁ := increasing_area_pattern gp P 1 2 4 7 8 (by decide)
  have r₂ := increasing_area_pattern gp P 2 1 3 5 6 (by decide)
  have r₃ := increasing_area_pattern gp P 2 1 3 7 8 (by decide)
  have r₄ := increasing_area_pattern gp P 2 1 4 6 8 (by decide)
  have r₅ := increasing_area_pattern gp P 5 2 3 6 8 (by decide)
  obtain ⟨outer,inner,first,outside,next,extreme⟩ := h
  clear gp
  simp (config := {decide := true}) only [AreaProductPattern,SectorSigns,InTriangleCertificate,
    extendSigns,if_true,if_false] at *
  grind (splits := 256)

/-- If the next point is past vw but behind uv, its extremality already
fixes the side of vq, regardless of the third point past uv. -/
theorem end_order_separate_support {V : Finset (Space 2)} (gp : GeneralPosition V) (P : Fin 9 ↪ ↥V)
    (h : EndOrientations (extendSigns (RealSigns P))) (later : extendSigns (RealSigns P) 1 2 8=true) :
    RealSigns P 2 5 6=true := by
  have r₁ := increasing_area_pattern gp P 2 0 1 4 5 (by decide)
  have r₂ := increasing_area_pattern gp P 2 1 3 4 8 (by decide)
  have r₃ := increasing_area_pattern gp P 2 1 3 5 6 (by decide)
  have r₄ := increasing_area_pattern gp P 2 1 3 5 8 (by decide)
  have r₅ := increasing_area_pattern gp P 2 4 5 6 8 (by decide)
  have r₆ := increasing_area_pattern gp P 5 2 3 6 8 (by decide)
  obtain ⟨outer,inner,first,outside,next,extreme⟩ := h
  clear gp
  simp (config := {decide := true}) only [AreaProductPattern,SectorSigns,InTriangleCertificate,
    extendSigns,if_true,if_false] at *
  grind (splits := 256)

end
end ConvexHoles.Hexagon
