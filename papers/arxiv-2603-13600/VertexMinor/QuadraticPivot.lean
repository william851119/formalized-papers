import VertexMinor.QuadraticAlgebra

namespace VertexMinor
open Matrix Finset EvenDegeneracy.Random
open scoped Matrix Classical
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "V" => I→Bit

def clearTwo (i j : I) (x : V) : V := Function.update (Function.update x j 0) i 0

def axis (i : I) : V := Pi.single i 1

def slope (A : Matrix I I Bit) (i j k : I) : V :=
  clearDiag j *ᵥ (clearDiag i *ᵥ (A *ᵥ axis k))

def constant (f : V→Bit) (k : I) := f (axis k)+f 0

private theorem move_clear (i : I) (x y : V) :
    (clearDiag i *ᵥ x) ⬝ᵥ y = x ⬝ᵥ (clearDiag i *ᵥ y) := by
  rw [dotProduct_mulVec,←vecMul_transpose,show (clearDiag i)ᵀ=clearDiag i from diagonal_transpose _]

private theorem coefficient (A : Matrix I I Bit) (i j k : I) (x : V) :
    clearTwo i j x ⬝ᵥ (A *ᵥ axis k) = x ⬝ᵥ slope A i j k := by
  simp only [clearTwo,←cleared,move_clear,slope]

omit [Fintype I] in
private theorem replace_pair (i j : I) (ne : i≠j) (x : V) (a b : Bit) :
    Function.update (Function.update x i a) j b =
      clearTwo i j x + a • axis i + b • axis j := by
  funext k
  by_cases h : k=i <;> by_cases l : k=j <;> simp_all [clearTwo,axis,
    Pi.smul_apply,smul_eq_mul,Ne.symm]

/-- Split off the pivot monomial and retain the two affine coefficients on the other variables. -/
theorem pivot_value {f : V→Bit} {A} (h : HasPolar f A) (i j : I) (ne : i≠j) (entry : A i j=1)
    (x : V) (a b : Bit) :
    f (Function.update (Function.update x i a) j b) =
      f (clearTwo i j x) + (a*b+a*affineBit (slope A i j i) (constant f i) x+
        b*affineBit (slope A i j j) (constant f j) x) := by
  rw [replace_pair i j ne]
  have cross : axis i ⬝ᵥ (A *ᵥ axis j)=1 := by
    simpa [axis,mulVec_single_one,single_one_dotProduct,col] using entry
  rcases bit_cases a with rfl|rfl <;> rcases bit_cases b with rfl|rfl <;>
    simp only [zero_smul,one_smul,zero_mul,one_mul,zero_add,add_zero,polar_add_value f A h,
      add_dotProduct,coefficient,cross,constant,affineBit] <;> ring

end
end VertexMinor
