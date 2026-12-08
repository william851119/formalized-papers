import VertexMinor.FairCharacter
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

namespace VertexMinor.Fair
open Finset Matrix EvenDegeneracy.Random
open scoped Classical
noncomputable section
variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [Nonempty J]

/-- The Fourier transform of the law obtained by choosing a pivot mask uniformly. -/
def maskCoefficient (Y : J→I→F₂) (a : I→F₂) : ℝ :=
  (∑ j,character (a ⬝ᵥ Y j))/Fintype.card J

omit [Nonempty J] in
private theorem missing_fourier (Y : J→I→F₂) (v : I→F₂) (miss : ∀ j,Y j≠v) :
    ∑ a,maskCoefficient Y a * character (a ⬝ᵥ v)=0 := by
  have ne (j : J) : Y j+v≠0 := by
    intro eq
    apply miss j
    funext i
    have h := congrFun eq i
    change Y j i+v i=0 at h
    rcases bit_cases (Y j i) with e|e <;> rcases bit_cases (v i) with q|q <;>
      rw [e,q] at h ⊢ <;> first | rfl | exact (by decide : (1 : F₂)≠0) (by simpa using h) | contradiction
  simp only [maskCoefficient,div_mul_eq_mul_div]
  simp only [div_eq_mul_inv,←sum_mul]
  apply mul_eq_zero_of_left
  simp_rw [sum_mul,←character_add,←dotProduct_add]
  rw [sum_comm]
  exact sum_eq_zero (fun j _=>by rw [dot_orthogonal,if_neg (ne j)])

/-- If some target toggle is absent, the sum of squared nonconstant Fourier
coefficients is at least the reciprocal of the size of the target group. -/
theorem missing_energy (Y : J→I→F₂) (miss : ¬Function.Surjective Y) :
    1≤ (Fintype.card (I→F₂):ℝ)*∑ a∈univ.erase 0,(maskCoefficient Y a)^2 := by
  obtain ⟨v,hv⟩ := not_forall.mp miss
  have off := missing_fourier Y v (fun j h=>hv ⟨j,h⟩)
  let f (a : I→F₂) := maskCoefficient Y a*character (a ⬝ᵥ v)
  have f0 : f 0=1 := by simp [f,maskCoefficient,character,Fintype.card_ne_zero]
  have sub := sum_erase_add (s:=(univ:Finset (I→F₂))) f (mem_univ 0)
  change (∑ a,f a)=0 at off
  rw [off,f0] at sub
  have sum : ∑ a∈univ.erase 0,f a= -1 := by linarith
  have bound := sum_mul_sq_le_sq_mul_sq ((univ:Finset (I→F₂)).erase 0) (fun _=>1) f
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at bound
  have sq (a : I→F₂) : f a^2=(maskCoefficient Y a)^2 := by
    dsimp [f]
    rw [mul_pow]
    unfold character
    split <;> ring
  rw [sum] at bound
  simp only [sq,neg_one_sq] at bound
  exact bound.trans (mul_le_mul_of_nonneg_right
    (by exact_mod_cast (card_le_univ (univ.erase (0:I→F₂)))) (sum_nonneg (fun _ _=>sq_nonneg _)))

end
end VertexMinor.Fair
