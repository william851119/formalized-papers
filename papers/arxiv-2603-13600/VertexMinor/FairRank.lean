import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Finset.SymmDiff

namespace VertexMinor.Fair
set_option backward.isDefEq.respectTransparency false
open Finset Matrix Module
open scoped Classical
noncomputable section
abbrev F₂ := ZMod 2
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Extend an invertible pivot block by zero on the auxiliary vertices omitted by the mask. -/
def pad (S : Finset I) (A : Matrix S S F₂) : Matrix I I F₂ := fun i j=>
  if hi : i∈S then if hj : j∈S then A ⟨i,hi⟩ ⟨j,hj⟩ else 0 else 0

omit [Fintype I] in
theorem pad_symm (S : Finset I) {A : Matrix S S F₂} (sym : A.IsSymm) : (pad S A).IsSymm := by
  ext i j
  by_cases hi : i∈S <;> by_cases hj : j∈S <;> simp [pad,hi,hj,Matrix.transpose_apply, sym.apply]

private theorem pad_mul_inside (S : Finset I) (A : Matrix S S F₂) (x : I→F₂) (i : S) :
    (pad S A *ᵥ x) i.val = (A *ᵥ fun j:S=>x j.val) i := by
  let f (j : I) := pad S A i.val j*x j
  change ∑ j,f j=∑ j:S,A i j*x j.val
  rw [←sum_subset (subset_univ S) (fun j _ hj=>show f j=0 by simp [f,pad,i.prop,hj])]
  rw [←Finset.sum_attach S f]
  exact sum_congr rfl (fun j _=>by simp [f,pad,i.prop,j.prop])

private theorem pad_mul_outside (S : Finset I) (A : Matrix S S F₂) (x : I→F₂) {i} (hi : i∉S) :
    (pad S A *ᵥ x) i = 0 := by simp [mulVec,dotProduct,pad,hi]

theorem pad_dot (S : Finset I) (A : Matrix S S F₂) (x y : I→F₂) :
    x ⬝ᵥ (pad S A *ᵥ y) = (fun i:S=>x i.val) ⬝ᵥ (A *ᵥ fun j:S=>y j.val) := by
  let f (j : I) := x j*(pad S A *ᵥ y) j
  change ∑ j,f j=∑ j:S,x j.val*(A *ᵥ fun u:S=>y u.val) j
  rw [←sum_subset (subset_univ S) (fun j _ hj=>show f j=0 by simp [f,pad_mul_outside _ _ _ hj])]
  rw [←sum_attach S f]
  exact sum_congr rfl (fun j _=>by simp only [f,pad_mul_inside])

private theorem of_zero {S : Finset I} {A : Matrix S S F₂} (unit : IsUnit A)
    {x : I→F₂} (h : pad S A *ᵥ x=0) (i : S) : x i.val=0 := by
  have zero : A *ᵥ (fun j:S=>x j.val)=0 := by
    funext j
    simpa only [←pad_mul_inside,Pi.zero_apply] using congrFun h j.val
  obtain ⟨u,eq⟩ := unit
  have inverse := congrArg ((↑(u⁻¹) : Matrix S S F₂) *ᵥ ·) zero
  rw [mulVec_mulVec,←eq,Units.inv_mul,one_mulVec,mulVec_zero] at inverse
  exact congrFun inverse i

/-- Two different choices of pivot vertices give quadratic forms whose
difference has rank at least the number of vertices selected only once. -/
theorem pivot_difference_rank (S T : Finset I) (A : Matrix S S F₂) (B : Matrix T T F₂)
    (uA : IsUnit A) (uB : IsUnit B) :
    (S\T).card + (T\S).card ≤ (pad S A-pad T B).rank := by
  let D := (pad S A-pad T B).mulVecLin
  let K := LinearMap.ker D
  let read (x : K) : ((↥(S∩T)) → F₂) × ((↥((S∪T)ᶜ)) → F₂) :=
    (fun i=>(pad S A *ᵥ x.val) i.val,fun i=>x.val i.val)
  let f : K →ₗ[F₂] ((↥(S∩T)) → F₂) × ((↥((S∪T)ᶜ)) → F₂) := {
    toFun := read
    map_add' x y := by ext i <;> simp [read,mulVec_add]
    map_smul' c x := by ext i <;> simp [read,mulVec_smul] }
  have inj : Function.Injective f := by
    apply (LinearMap.ker_eq_bot.mp ?_)
    apply LinearMap.ker_eq_bot'.mpr
    intro x fx
    have common : pad S A *ᵥ x.val=pad T B *ᵥ x.val := by
      apply sub_eq_zero.mp
      simpa only [D,K,LinearMap.mem_ker,Matrix.mulVecLin_apply,sub_mulVec] using x.prop
    have zero : pad S A *ᵥ x.val=0 := by
      funext i
      by_cases hi : i∈S
      · by_cases hj : i∈T
        · exact congrFun (congrArg Prod.fst fx) (⟨i,mem_inter.mpr ⟨hi,hj⟩⟩ : ↥(S∩T))
        · exact (congrFun common i).trans (pad_mul_outside T B x.val hj)
      · exact pad_mul_outside S A x.val hi
    apply Subtype.ext
    funext i
    by_cases hi : i∈S
    · exact of_zero uA zero ⟨i,hi⟩
    by_cases hj : i∈T
    · exact of_zero uB (common.symm.trans zero) ⟨i,hj⟩
    · exact congrFun (congrArg Prod.snd fx) (⟨i,by simp [hi,hj]⟩ : ↥((S∪T)ᶜ))
  have dim := LinearMap.finrank_le_finrank_of_injective inj
  simp only [Module.finrank_prod,Module.finrank_pi,Fintype.card_coe,Finset.card_compl] at dim
  have rank := D.finrank_range_add_finrank_ker
  rw [Module.finrank_pi] at rank
  change (pad S A-pad T B).rank + Module.finrank F₂ K=Fintype.card I at rank
  have u := card_union_add_card_inter S T
  have dS := card_sdiff_add_card_inter S T
  have dT := card_sdiff_add_card_inter T S
  rw [inter_comm T S] at dT
  have total := card_le_univ (S∪T)
  omega

end
end VertexMinor.Fair
