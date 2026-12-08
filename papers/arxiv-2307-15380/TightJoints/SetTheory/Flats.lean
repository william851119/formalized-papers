import TightJoints.SetTheory.Nodes
import KKEntropy.ProjectedFlats
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions

namespace TightJoints.SetTheory.Projected
open Finset Polynomial
open scoped Classical Polynomial
noncomputable section
variable {V K : Type*} [Field K] [DecidableEq V] {e : V ↪ K} {r d : ℕ}

theorem point_factor {D E : Finset V} (sub : E⊆D) :
    vertex e D=vertex e E*vertex e (D\E) := by
  nth_rw 1 [←union_sdiff_of_subset sub]
  rw [vertex,prod_union (disjoint_left.mpr (by intro x hx hx'; exact (mem_sdiff.mp hx').2 hx))]
  rfl

/-- Evaluate all products of the vertex polynomial of E with a polynomial of
degree strictly below its codimension in the original intersection. -/
def tangentMap (N : Nodes e d) (E : Finset V) :
    degreeLT K (r-E.card) →ₗ[K] (Fin d→K) where
  toFun q := fun j => (vertex e E).eval (N.node j)*q.val.eval (N.node j)
  map_add' a b := by ext j; simp [mul_add]
  map_smul' a q := by ext j; simp [eval_smul,mul_left_comm]

def vertexFlat (N : Nodes e d) (E : Finset V) : AffineSubspace K (Fin d→K) :=
  AffineSubspace.mk' (fun j => (vertex e E).eval (N.node j)*(N.node j)^(r-E.card))
    (LinearMap.range (tangentMap (r:=r) N E))

omit [DecidableEq V] in
theorem flat_dimension (N : Nodes e d) (E : Finset V) (hd : 0<d) (bound : r-E.card≤d) :
    Module.finrank K (vertexFlat (r:=r) N E).direction=r-E.card := by
  have inj : Function.Injective (tangentMap (r:=r) N E) := by
    intro p q eq
    apply Subtype.ext
    apply eq_of_natDegree_lt_card_of_eval_eq _ _ N.node.injective
    · intro j
      have h := congrFun eq j
      apply mul_left_cancel₀ (a:=(vertex e E).eval (N.node j)) ?_ h
      simp only [vertex,eval_prod,eval_sub,eval_X,eval_C,ne_eq,prod_eq_zero_iff,sub_eq_zero]
      exact fun ⟨x,_,bad⟩ => N.avoid j x bad
    · have less (p : degreeLT K (r-E.card)) : p.val.natDegree<d := by
        by_cases zero : p.val=0
        · simpa [zero] using hd
        exact ((natDegree_lt_iff_degree_lt zero).mpr (mem_degreeLT.mp p.property)).trans_le bound
      simp [less]
  rw [vertexFlat,AffineSubspace.direction_mk',LinearMap.finrank_range_of_inj inj,
    (degreeLTEquiv K _).finrank_eq,Module.finrank_fintype_fun_eq_card,Fintype.card_fin]

theorem point_mem_flat (N : Nodes e d) {D E : Finset V} (sz : D.card=r) (sub : E⊆D) :
    (fun j => (vertex e D).eval (N.node j))∈vertexFlat (r:=r) N E := by
  let s := r-E.card
  let T : {p : K[X] // p.Monic ∧ p.natDegree=s} := ⟨vertex e (D\E),monic_vertex ..,by
    rw [degree_vertex,card_sdiff_of_subset sub,sz]⟩
  let q := monicEquivDegreeLT s T
  have eq : X^s+q.val=T.val := congrArg Subtype.val ((monicEquivDegreeLT s).symm_apply_apply T)
  rw [vertexFlat,AffineSubspace.mem_mk']
  refine ⟨q,?_⟩
  funext j
  have eval := congrArg (Polynomial.eval (N.node j)) eq
  simp only [eval_add,eval_pow,eval_X] at eval
  change (vertex e E).eval (N.node j)*q.val.eval (N.node j)=
    (vertex e D).eval (N.node j)-(vertex e E).eval (N.node j)*(N.node j)^s
  rw [point_factor sub,eval_mul]
  change _=(vertex e E).eval (N.node j)*T.val.eval (N.node j)-_
  rw [←eval]
  ring

theorem deletion_mem_direction (N : Nodes e d) {D E : Finset V} (sz : D.card=r)
    (sub : E⊆D) {v : V} (hv : v∈D\E) :
    (fun j => (vertex e (D.erase v)).eval (N.node j)) ∈ (vertexFlat (r:=r) N E).direction := by
  obtain ⟨vd,ve⟩ := mem_sdiff.mp hv
  have small : E⊆D.erase v := fun y hy => mem_erase.mpr ⟨fun eq => ve (eq ▸ hy),sub hy⟩
  have lt : E.card<D.card := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨sub,fun eq => ve (eq ▸ vd)⟩)
  let q := vertex e (D.erase v\E)
  have sq : q∈degreeLT K (r-E.card) := by
    rw [mem_degreeLT,←natDegree_lt_iff_degree_lt (monic_vertex ..).ne_zero]
    rw [degree_vertex,card_sdiff_of_subset small,card_erase_of_mem vd,←sz]
    omega
  rw [vertexFlat,AffineSubspace.direction_mk']
  refine ⟨⟨q,sq⟩,?_⟩
  funext j
  rw [point_factor small,eval_mul]
  rfl

end
end TightJoints.SetTheory.Projected
