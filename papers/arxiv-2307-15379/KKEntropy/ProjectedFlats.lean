import KKEntropy.ProjectedLines
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions

namespace KKEntropy.Questions
open Finset Polynomial Higher.Induced
open scoped Classical Polynomial
noncomputable section
variable {V : Type*} [DecidableEq V] {e : V ↪ ℝ} {r : ℕ}

theorem point_factor {D E : Finset V} (sub : E⊆D) :
    point e D=point e E*point e (D\E) := by
  nth_rw 1 [←union_sdiff_of_subset sub]
  rw [point,prod_union (disjoint_left.mpr (by intro x hx hx'; exact (mem_sdiff.mp hx').2 hx))]
  rfl

/-- Evaluate all products of the vertex polynomial of E with a polynomial of
degree strictly below its codimension in the original intersection. -/
def tangentMap (N : EvaluationNodes e r) (E : Finset V) :
    degreeLT ℝ (r-E.card) →ₗ[ℝ] (Fin r→ℝ) where
  toFun q := fun j => (point e E).eval (N.node j)*q.val.eval (N.node j)
  map_add' a b := by ext j; simp [mul_add]
  map_smul' a q := by ext j; simp [eval_smul,mul_left_comm]

def vertexFlat (N : EvaluationNodes e r) (E : Finset V) : AffineSubspace ℝ (Fin r→ℝ) :=
  AffineSubspace.mk' (fun j => (point e E).eval (N.node j)*(N.node j)^(r-E.card))
    (LinearMap.range (tangentMap N E))

omit [DecidableEq V] in
theorem flat_dimension (N : EvaluationNodes e r) (hr : 0<r) (E : Finset V) :
    Module.finrank ℝ (vertexFlat N E).direction=r-E.card := by
  have inj : Function.Injective (tangentMap N E) := by
    intro p q eq
    apply Subtype.ext
    apply eq_of_natDegree_lt_card_of_eval_eq _ _ N.injective
    · intro j
      have h := congrFun eq j
      apply mul_left_cancel₀ (a:=(point e E).eval (N.node j)) ?_ h
      simp only [point,eval_prod,eval_sub,eval_X,eval_C,ne_eq,prod_eq_zero_iff,sub_eq_zero]
      exact fun ⟨x,_,bad⟩ => N.avoid j x bad
    · have less (p : degreeLT ℝ (r-E.card)) : p.val.natDegree<r := by
        by_cases zero : p.val=0
        · simpa [zero] using hr
        exact ((natDegree_lt_iff_degree_lt zero).mpr (mem_degreeLT.mp p.property)).trans_le (Nat.sub_le ..)
      simp [max_lt_iff,less]
  rw [vertexFlat,AffineSubspace.direction_mk',LinearMap.finrank_range_of_inj inj,
    (degreeLTEquiv ℝ _).finrank_eq,Module.finrank_fintype_fun_eq_card,Fintype.card_fin]

theorem point_mem_flat (N : EvaluationNodes e r) {D E : Finset V} (sz : D.card=r) (sub : E⊆D) :
    (fun j => (point e D).eval (N.node j))∈vertexFlat N E := by
  let s := r-E.card
  let T : {p : ℝ[X] // p.Monic ∧ p.natDegree=s} := ⟨point e (D\E),point_monic ..,by
    rw [point_degree,card_sdiff_of_subset sub,sz]⟩
  let q := monicEquivDegreeLT s T
  have eq : X^s+q.val=T.val := congrArg Subtype.val ((monicEquivDegreeLT s).symm_apply_apply T)
  rw [vertexFlat,AffineSubspace.mem_mk']
  refine ⟨q,?_⟩
  funext j
  have eval := congrArg (Polynomial.eval (N.node j)) eq
  simp only [eval_add,eval_pow,eval_X] at eval
  change (point e E).eval (N.node j)*q.val.eval (N.node j)=
    (point e D).eval (N.node j)-(point e E).eval (N.node j)*(N.node j)^s
  rw [point_factor sub,eval_mul]
  change _=(point e E).eval (N.node j)*T.val.eval (N.node j)-_
  rw [←eval]
  ring

theorem deletion_mem_direction (N : EvaluationNodes e r) {D E : Finset V} (sz : D.card=r)
    (sub : E⊆D) {v : V} (hv : v∈D\E) :
    (fun j => (point e (D.erase v)).eval (N.node j)) ∈ (vertexFlat N E).direction := by
  obtain ⟨vd,ve⟩ := mem_sdiff.mp hv
  have small : E⊆D.erase v := fun y hy => mem_erase.mpr ⟨fun eq => ve (eq ▸ hy),sub hy⟩
  have lt : E.card<D.card := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨sub,fun eq => ve (eq ▸ vd)⟩)
  let q := point e (D.erase v\E)
  have sq : q∈degreeLT ℝ (r-E.card) := by
    rw [mem_degreeLT,←natDegree_lt_iff_degree_lt (point_monic ..).ne_zero]
    rw [point_degree,card_sdiff_of_subset small,card_erase_of_mem vd,←sz]
    omega
  rw [vertexFlat,AffineSubspace.direction_mk']
  refine ⟨⟨q,sq⟩,?_⟩
  funext j
  change _=(point e (D.erase v)).eval (N.node j)
  rw [point_factor small,eval_mul]
  rfl

end
end KKEntropy.Questions
