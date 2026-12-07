import ConvexHoles.HexagonAreaSigns
import ConvexHoles.SignatureConvexity

namespace ConvexHoles.Hexagon
open scoped Classical
noncomputable section

set_option maxHeartbeats 2000000

/-- Three consecutive apices on the convex inner layer turn counterclockwise.
The eight point labels are d,a,b,l,p,r,h,k, where h,a,b,k are the four
consecutive base vertices. The orientation premises are the three fan
triangles and the supporting lines of the outer layer. -/
theorem consecutive_apex_turn {V : Finset (Space 2)} (gp : GeneralPosition V) (P : Fin 8 ↪ ↥V)
    (base : extendSigns (RealSigns P) 6 1 2=true ∧
      extendSigns (RealSigns P) 6 1 7=true ∧
      extendSigns (RealSigns P) 6 2 7=true ∧
      extendSigns (RealSigns P) 1 2 7=true)
    (support : extendSigns (RealSigns P) 6 1 3=true ∧
      extendSigns (RealSigns P) 6 1 5=true ∧
      extendSigns (RealSigns P) 1 2 3=true ∧
      extendSigns (RealSigns P) 1 2 4=true ∧
      extendSigns (RealSigns P) 1 2 5=true ∧
      extendSigns (RealSigns P) 2 7 5=true)
    (fan : extendSigns (RealSigns P) 0 6 1=true ∧
      extendSigns (RealSigns P) 0 6 3=true ∧
      extendSigns (RealSigns P) 0 3 1=true ∧
      extendSigns (RealSigns P) 0 1 2=true ∧
      extendSigns (RealSigns P) 0 1 4=true ∧
      extendSigns (RealSigns P) 0 4 2=true ∧
      extendSigns (RealSigns P) 0 2 5=true ∧
      extendSigns (RealSigns P) 0 5 7=true)
    (extreme : ¬InTriangleCertificate (extendSigns (RealSigns P)) 3 0 4 5 ∧
      ¬InTriangleCertificate (extendSigns (RealSigns P)) 3 5 4 0 ∧
      ¬InTriangleCertificate (extendSigns (RealSigns P)) 4 0 3 5 ∧
      ¬InTriangleCertificate (extendSigns (RealSigns P)) 4 5 3 0 ∧
      ¬InTriangleCertificate (extendSigns (RealSigns P)) 5 0 3 4 ∧
      ¬InTriangleCertificate (extendSigns (RealSigns P)) 5 4 3 0) :
    RealSigns P 3 4 5=true := by
  have r1 := increasing_area_pattern gp P 1 2 3 4 5 (by decide)
  have r2 := increasing_area_pattern gp P 1 0 2 4 6 (by decide)
  have r3 := increasing_area_pattern gp P 1 0 2 4 5 (by decide)
  have r4 := increasing_area_pattern gp P 0 1 2 4 5 (by decide)
  have r5 := increasing_area_pattern gp P 0 1 3 4 5 (by decide)
  have r6 := increasing_area_pattern gp P 0 1 3 5 6 (by decide)
  have r7 := increasing_area_pattern gp P 6 0 1 3 4 (by decide)
  have r8 := increasing_area_pattern gp P 7 1 2 5 6 (by decide)
  have r9 := increasing_area_pattern gp P 3 0 1 4 6 (by decide)
  have r10 := increasing_area_pattern gp P 4 1 2 5 6 (by decide)
  have r11 := increasing_area_pattern gp P 4 1 3 5 6 (by decide)
  have r12 := increasing_area_pattern gp P 4 0 1 2 5 (by decide)
  have r13 := increasing_area_pattern gp P 4 0 2 5 6 (by decide)
  have r14 := increasing_area_pattern gp P 4 0 3 5 6 (by decide)
  have r15 := increasing_area_pattern gp P 5 0 1 2 7 (by decide)
  have r16 := increasing_area_pattern gp P 5 0 1 6 7 (by decide)
  have r17 := increasing_area_pattern gp P 5 0 1 3 4 (by decide)
  clear gp
  simp (config := {decide := true}) only [AreaProductPattern,InTriangleCertificate,extendSigns,
    if_true,if_false] at *
  by_contra bad
  cases e₁ : RealSigns P 0 4 5 with
  | false => simp_all
  | true =>
    cases e₂ : RealSigns P 0 3 4 with
    | false => simp_all
    | true =>
      cases e₃ : RealSigns P 1 4 5 with
      | false => simp_all
      | true => cases e₄ : RealSigns P 3 4 6 <;> simp_all

end
end ConvexHoles.Hexagon
