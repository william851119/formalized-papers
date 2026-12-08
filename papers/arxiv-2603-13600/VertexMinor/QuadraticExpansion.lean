import VertexMinor.QuadraticPivot
import VertexMinor.QuadraticSampling

namespace VertexMinor
open Matrix Finset EvenDegeneracy.Random
open scoped Matrix Classical
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "V" => I→Bit

private theorem mean_add (p : ℝ) (hp : 0≤p) (hq : p≤1) (g h : V→ℝ) :
    bitMean p hp hq (fun x=>g x+h x)=bitMean p hp hq g+bitMean p hp hq h := by
  simp [bitMean,mul_add,sum_add_distrib]

private theorem mean_const_mul (p : ℝ) (hp : 0≤p) (hq : p≤1) (c : ℝ) (g : V→ℝ) :
    bitMean p hp hq (fun x=>c*g x)=c*bitMean p hp hq g := by
  unfold bitMean
  rw [mul_sum]
  apply sum_congr rfl
  intro _ _
  ring

/-- Equations (1) and (2) turn the biased quadratic sign into four smaller quadratic signs. -/
theorem pivot_bias {p : ℝ} (hp : 0≤p) (hq : p≤1) {f : V→Bit} {A} (h : HasPolar f A)
    (i j : I) (ne : i≠j) (entry : A i j=1) :
    let g := fun x=>f (clearTwo i j x)
    let a := affineBit (slope A i j i) (constant f i)
    let b := affineBit (slope A i j j) (constant f j)
    bias p hp hq f = (1-2*p)*bias p hp hq g + p*(1-2*p)*bias p hp hq (fun x=>g x+a x) +
      p*(1-2*p)*bias p hp hq (fun x=>g x+b x) + 2*p^2*bias p hp hq (fun x=>g x+a x*b x) := by
  intro g a b
  change bitMean p hp hq (fun x=>character (f x))=_
  rw [bitMean_resample p hp hq j _,bitMean_resample p hp hq i _]
  have localEq (x : V) :
      (∑u : Bit, bitMass p u * ∑v : Bit,bitMass p v*character (f (Function.update (Function.update x i u) j v))) =
        (1-2*p)*character (g x) + p*(1-2*p)*character (g x+a x) +
        p*(1-2*p)*character (g x+b x) + 2*p^2*character (g x+a x*b x) := by
    simp only [pivot_value h i j ne entry]
    change (∑u : Bit, bitMass p u * ∑v : Bit,bitMass p v*character (g x+(u*v+u*a x+v*b x)))=_
    simp_rw [character_add (g x)]
    have factor (u v : Bit) : bitMass p v*(character (g x)*character (u*v+u*a x+v*b x)) =
        character (g x)*(bitMass p v*character (u*v+u*a x+v*b x)) := by ring
    simp_rw [factor,←mul_sum,mul_left_comm (bitMass p _) (character (g x)),←mul_sum]
    rw [character_product]
    ring
  simp only [localEq,mean_add,mean_const_mul]
  rfl

end
end VertexMinor
