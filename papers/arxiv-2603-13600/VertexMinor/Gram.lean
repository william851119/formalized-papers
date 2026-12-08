import VertexMinor.KroneckerRank
import VertexMinor.Quadratic
import EvenDegeneracy.Random.GraphLaw
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.Algebra.CharP.Two

namespace VertexMinor
set_option backward.isDefEq.respectTransparency false
open Finset Matrix SimpleGraph EvenDegeneracy.Random
open scoped Classical Matrix Kronecker
noncomputable section
variable {U R : Type*} [Fintype U] [Fintype R] [DecidableEq U]

def gramBit (M : Matrix R R Bit) (X : U×R→Bit) (e : Pair U) : Bit :=
  (fun j=>X (e.val.out.1,j)) ⬝ᵥ (M *ᵥ fun j=>X (e.val.out.2,j))

def maskGraph (S : Finset (Pair U)) : SimpleGraph U :=
  decode (fun e=>if e∈S then 1 else 0)

private def arrow (e : Pair U) : Matrix U U Bit :=
  fun i j=>if i=e.val.out.1 ∧ j=e.val.out.2 then 1 else 0

omit [Fintype U] in
private theorem edge_entry (e : Pair U) (i j : U) :
    arrow e i j+arrow e j i = if s(i,j)=e.val then 1 else 0 := by
  have rep : s(e.val.out.1,e.val.out.2)=e.val := e.val.out_eq
  have sep : e.val.out.1≠e.val.out.2 := by
    intro eq
    have h : e.val.IsDiag := by rw [←rep]; exact eq
    exact e.prop h
  have eq : s(i,j)=e.val ↔ (i=e.val.out.1 ∧ j=e.val.out.2) ∨
      (i=e.val.out.2 ∧ j=e.val.out.1) := by
    calc
      _ ↔ s(i,j)=s(e.val.out.1,e.val.out.2) := by rw [rep]
      _ ↔ _ := Sym2.eq_iff
  rw [if_congr eq rfl rfl]
  unfold arrow
  split_ifs <;> first | rfl | exfalso; grind

omit [Fintype U] in
private theorem mask_entry (S : Finset (Pair U)) (i j : U) :
    (maskGraph S).adjMatrix Bit i j = ∑e∈S,(arrow e i j+arrow e j i) := by
  simp_rw [edge_entry]
  by_cases ij : i=j
  · subst j
    have off (e : Pair U) : s(i,i)≠e.val := fun h=>e.prop (h ▸ (Sym2.mk_isDiag_iff.mpr rfl))
    simp [off,SimpleGraph.adjMatrix_apply]
  · let e : Pair U := ⟨s(i,j),ij⟩
    have hit : (maskGraph S).Adj i j ↔ e∈S := by
      change e.val∈(maskGraph S).edgeSet ↔ _
      by_cases h : e∈S <;> simp [maskGraph,decode_edge,h]
    have eq (b : Pair U) : s(i,j)=b.val ↔ b=e := by
      change e.val=b.val ↔ b=e
      rw [Subtype.val_inj,eq_comm]
    simp only [eq,SimpleGraph.adjMatrix_apply,hit,sum_ite_eq']

private theorem one_arrow (e : Pair U) (M : Matrix R R Bit) (X Y : U×R→Bit) :
    X ⬝ᵥ ((arrow e ⊗ₖ M) *ᵥ Y) =
      (fun j=>X (e.val.out.1,j)) ⬝ᵥ (M *ᵥ fun j=>Y (e.val.out.2,j)) := by
  simp only [dotProduct,mulVec,kroneckerMap_apply,Fintype.sum_prod_type,arrow]
  simp only [ite_and,ite_mul,one_mul,zero_mul,mul_ite,mul_zero,sum_ite_irrel,sum_const_zero,
    sum_ite_eq',mem_univ,if_true]

omit [DecidableEq U] in
private theorem polynomial_polar (N : Matrix (U×R) (U×R) Bit) :
    HasPolar (fun X=> X ⬝ᵥ (N *ᵥ X)) (N+Nᵀ) := by
  intro x y
  simp only [mulVec_add,add_dotProduct,dotProduct_add,mulVec_zero,zero_dotProduct,add_zero,
    add_mulVec,dotProduct_transpose_mulVec]
  linear_combination CharTwo.add_self_eq_zero (x ⬝ᵥ N *ᵥ x) + CharTwo.add_self_eq_zero (y ⬝ᵥ N *ᵥ y)

theorem gram_polar (M : Matrix R R Bit) (symm : M.IsSymm) (S : Finset (Pair U)) :
    HasPolar (fun X=>∑ e∈S,gramBit M X e) ((maskGraph S).adjMatrix Bit ⊗ₖ M) := by
  intro x y
  have per (e : Pair U) := polynomial_polar (arrow e ⊗ₖ M) x y
  simp only [←one_arrow,gramBit] at *
  simp only [←sum_add_distrib]
  simp_rw [per]
  simp only [dotProduct,mulVec,kroneckerMap_apply,mask_entry,Matrix.add_apply,transpose_apply,
    Finset.mul_sum,Finset.sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro e _
  rw [add_mul, symm.apply j.2 i.2]
  ring

end
end VertexMinor
