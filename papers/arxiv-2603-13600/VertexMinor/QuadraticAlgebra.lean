import VertexMinor.QuadraticRank

namespace VertexMinor
open Matrix Finset EvenDegeneracy.Random
open scoped Matrix Classical
noncomputable section
variable {I : Type*} [Fintype I]
local notation "V" => I→Bit

theorem polar_add_value (f : V→Bit) (A : Matrix I I Bit) (h : HasPolar f A) (x y : V) :
    f (x+y)=f x+f y+f 0+x ⬝ᵥ (A *ᵥ y) := by
  linear_combination h x y - CharTwo.add_self_eq_zero (f x) - CharTwo.add_self_eq_zero (f y) -
    CharTwo.add_self_eq_zero (f 0)

theorem polar_translate {f : V→Bit} {A} (h : HasPolar f A) (z : V) :
    HasPolar (fun x=>f (x+z)) A := by
  intro x y
  simp only [polar_add_value f A h,add_dotProduct,zero_add]
  linear_combination CharTwo.add_self_eq_zero (f x) + CharTwo.add_self_eq_zero (f y) +
    CharTwo.add_self_eq_zero (f z) + CharTwo.add_self_eq_zero (f z) +
    CharTwo.add_self_eq_zero (f 0) + CharTwo.add_self_eq_zero (f 0) +
    CharTwo.add_self_eq_zero (x ⬝ᵥ A *ᵥ z) + CharTwo.add_self_eq_zero (y ⬝ᵥ A *ᵥ z)

def affineBit (a : V) (c : Bit) (x : V) := x ⬝ᵥ a+c

theorem polar_plus_affine {f : V→Bit} {A} (h : HasPolar f A) (a : V) (c : Bit) :
    HasPolar (fun x=>f x+affineBit a c x) A := by
  intro x y
  simp only [affineBit,add_dotProduct,zero_dotProduct,zero_add]
  linear_combination h x y + CharTwo.add_self_eq_zero (x ⬝ᵥ a) +
    CharTwo.add_self_eq_zero (y ⬝ᵥ a) + CharTwo.add_self_eq_zero c + CharTwo.add_self_eq_zero c

private theorem dot_outer (x y a b : V) :
    x ⬝ᵥ (vecMulVec a b *ᵥ y) = (x ⬝ᵥ a)*(y ⬝ᵥ b) := by
  rw [dotProduct_mulVec,vecMul_vecMulVec,smul_dotProduct,smul_eq_mul,dotProduct_comm b y]

theorem polar_plus_product {f : V→Bit} {A} (h : HasPolar f A) (a b : V) (c d : Bit) :
    HasPolar (fun x=>f x+affineBit a c x*affineBit b d x) (A+(vecMulVec a b+vecMulVec b a)) := by
  intro x y
  simp only [affineBit,add_dotProduct,zero_dotProduct,zero_add,add_mulVec,dotProduct_add,dot_outer]
  linear_combination h x y + CharTwo.add_self_eq_zero ((x ⬝ᵥ a)*(x ⬝ᵥ b)) +
    CharTwo.add_self_eq_zero ((y ⬝ᵥ a)*(y ⬝ᵥ b)) + CharTwo.add_self_eq_zero (c*(x ⬝ᵥ b)) +
    CharTwo.add_self_eq_zero (c*(y ⬝ᵥ b)) + CharTwo.add_self_eq_zero (d*(x ⬝ᵥ a)) +
    CharTwo.add_self_eq_zero (d*(y ⬝ᵥ a)) + CharTwo.add_self_eq_zero (c*d) + CharTwo.add_self_eq_zero (c*d)

variable [DecidableEq I]

theorem polar_diag {f : V→Bit} {A} (h : HasPolar f A) (i : I) : A i i=0 := by
  let e : V := Pi.single i 1
  have twice : e+e=0 := by funext j; exact CharTwo.add_self_eq_zero _
  have eq := h e e
  rw [twice] at eq
  simp only [e,mulVec_single_one,single_one_dotProduct,col,transpose_apply] at eq
  linear_combination -eq + CharTwo.add_self_eq_zero (f (Pi.single i 1)) + CharTwo.add_self_eq_zero (f 0)

theorem polar_pivot {f : V→Bit} {A} (h : HasPolar f A) (r : 0<A.rank) :
    ∃i j, i≠j ∧ A i j=1 := by
  by_contra! no
  have zero : A=0 := by
    ext i j
    by_cases e : i=j
    · subst j; exact polar_diag h i
    · exact (bit_cases _).resolve_right (no i j e)
  simp [zero] at r

end
end VertexMinor
