import ConvexHoles.CriticalLinearTransport
import ConvexHoles.WedgeOrder

namespace ConvexHoles
open Finset
open scoped Classical
noncomputable section

/-- Reflection across a horizontal axis, preserving the two separated colors. -/
def flipHeight : Space 2 ≃ₗ[ℝ] Space 2 where
  toFun p := WithLp.toLp 2 ![p 0,-p 1]
  invFun p := WithLp.toLp 2 ![p 0,-p 1]
  left_inv p := by ext i; fin_cases i <;> first | rfl | exact neg_neg _
  right_inv p := by ext i; fin_cases i <;> first | rfl | exact neg_neg _
  map_add' a b := by ext i; fin_cases i <;> first | rfl | exact neg_add _ _
  map_smul' z a := by ext i; fin_cases i <;> first | rfl | exact (mul_neg _ _).symm

@[simp] theorem flipHeight_zero (x : Space 2) : flipHeight x 0=x 0 := rfl

@[simp] theorem flipHeight_slope (c x : Space 2) : raySlope (flipHeight c) (flipHeight x)= -raySlope c x := by
  change (-x 1- -c 1)/(x 0-c 0)= -((x 1-c 1)/(x 0-c 0))
  ring

@[simp] theorem flipHeight_forward (A : Finset (Space 2)) (c : Space 2) :
    forwardRays (A.image flipHeight) (flipHeight c)=(forwardRays A c).image flipHeight := by
  simp [forwardRays,filter_image]

theorem flipHeight_index {A B : Finset (Space 2)} {c b : Space 2} (gp : GeneralPosition (A∪B))
    (ca : c∈A) (bb : b∈B) (sep : ∀a∈A,∀p∈B,a 0<p 0) :
    wedgeIndex (A.image flipHeight) (flipHeight c) (flipHeight b) + wedgeIndex A c b
      = (forwardRays A c).card := by
  let R := forwardRays A c
  have eq : R.filter (fun a=>raySlope c a<raySlope c b)=R.filter (fun a=>¬raySlope c b<raySlope c a) := by
    apply filter_congr
    intro a am
    have aa := (mem_filter.mp am).1
    have diff := raySlope_ne gp (mem_union_left B ca) (mem_union_left B aa) (mem_union_right A bb)
      (mem_filter.mp am).2.ne (sep c ca b bb).ne (fun e=>(sep a aa b bb).ne (congrArg (fun x : Space 2=>x 0) e))
    exact ⟨fun h=>not_lt_of_gt h,fun h=>(le_of_not_gt h).lt_of_ne diff⟩
  simp only [wedgeIndex,flipHeight_forward,filter_image,flipHeight_slope,neg_lt_neg_iff,
    card_image_of_injective _ flipHeight.injective]
  change (R.filter _).card+(R.filter _).card=R.card
  rw [eq,add_comm]
  exact card_filter_add_card_filter_not ..

theorem flipHeight_occupants {A B : Finset (Space 2)} {c : Space 2} (gp : GeneralPosition (A∪B))
    (ca : c∈A) (sep : ∀a∈A,∀p∈B,a 0<p 0) {i : ℕ} (valid : i≤(forwardRays A c).card) :
    (wedgeOccupants (A.image flipHeight) (B.image flipHeight) (flipHeight c) i).card=
      (wedgeOccupants A B c ((forwardRays A c).card-i)).card := by
  simp only [wedgeOccupants,filter_image,card_image_of_injective _ flipHeight.injective]
  congr 1
  apply filter_congr
  intro b bb
  have eq := flipHeight_index gp ca bb sep
  omega

end
end ConvexHoles
