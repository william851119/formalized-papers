import TightJoints.SetTheory.FlatModel
import Mathlib.Algebra.Polynomial.Roots

namespace TightJoints.SetTheory.Projected
open Finset Polynomial
open scoped Classical Polynomial
noncomputable section
variable {V K : Type*} [Field K] {d : ℕ}

/-- The vertex represented by the hyperplanes with parameters in S. -/
def vertex (t : V ↪ K) (S : Finset V) : K[X] := ∏ x∈S,(X-C (t x))

theorem monic_vertex (t : V ↪ K) (S : Finset V) : (vertex t S).Monic := monic_prod_X_sub_C _ _

@[simp] theorem degree_vertex (t : V ↪ K) (S : Finset V) : (vertex t S).natDegree=S.card := by
  simp [vertex]

@[simp] theorem zero_vertex (t : V ↪ K) (S : Finset V) (x : V) : (vertex t S).eval (t x)=0 ↔ x∈S := by
  simp [vertex,eval_prod,prod_eq_zero_iff,sub_eq_zero,t.injective.eq_iff]

theorem injective_vertex (t : V ↪ K) : Function.Injective (vertex t) := by
  intro S T eq; ext x; rw [←zero_vertex t S x,eq,zero_vertex]

/-- Size sufficient to choose the vertex parameters and d evaluation nodes
outside all pairwise collisions of the finite collection of vertex polynomials. -/
def fieldSize (v d : ℕ) := v+(2^v*2^v)*v+d

structure Nodes (t : V ↪ K) (d : ℕ) where
  node : Fin d ↪ K
  avoid : ∀ i v,node i≠t v
  separates : ∀ i,Function.Injective (fun S : Finset V => (vertex t S).eval (node i))

def nodes [DecidableEq V] [Fintype V] (large : Fin (fieldSize (Fintype.card V) d) ↪ K) :
    Σ t : V ↪ K, Nodes t d := by
  classical
  let v := Fintype.card V
  let t := (Fintype.equivFin V).toEmbedding.trans ((Fin.castLEEmb (show v≤fieldSize v d by
    unfold fieldSize; omega)).trans large)
  let pairs := (univ : Finset (Finset V × Finset V))
  let zeros (z : Finset V × Finset V) := (vertex t z.1-vertex t z.2).roots.toFinset
  let bad := univ.image t ∪ pairs.biUnion zeros
  have zc (z) : (zeros z).card≤v := by
    apply (Multiset.toFinset_card_le _).trans
    apply (card_roots' _).trans
    apply (natDegree_sub_le ..).trans
    simpa only [degree_vertex] using max_le (card_le_univ z.1) (card_le_univ z.2)
  have bc : bad.card≤v+((2^v)*(2^v))*v := by
    apply (card_union_le ..).trans
    apply Nat.add_le_add (card_image_le.trans (by simp [v]))
    apply card_biUnion_le.trans
    calc
      (∑z∈pairs,(zeros z).card) ≤ ∑_z∈pairs,v := sum_le_sum (fun z _ => zc z)
      _ = _ := by simp [pairs,v]
  let pool := (univ.map large)\bad
  have enough : d≤pool.card := by
    have count := card_sdiff_add_card_inter (univ.map large) bad
    have ib := card_le_card (inter_subset_right (s₁:=univ.map large) (s₂:=bad))
    have pc : (univ.map large).card=v+(2^v*2^v)*v+d := by rw [card_map,card_univ,Fintype.card_fin]; rfl
    rw [pc] at count
    change d≤((univ.map large)\bad).card
    omega
  let S := (exists_subset_card_eq enough).choose
  have spec := (exists_subset_card_eq enough).choose_spec
  have sub : S⊆pool := spec.1
  have ss : S.card=d := spec.2
  let e := (Fintype.equivFinOfCardEq (show Fintype.card ↥S=d by simpa using ss)).symm
  let node := e.toEmbedding.trans (Function.Embedding.subtype (fun z => z∈S))
  have miss (i : Fin d) : node i∉bad := (mem_sdiff.mp (sub (e i).property)).2
  refine ⟨t,node,fun i x eq => miss i (mem_union_left _ (eq ▸ mem_image_of_mem _ (mem_univ x))),?_⟩
  intro i D E eq
  by_contra ne
  have pn : vertex t D-vertex t E≠0 := sub_ne_zero.mpr ((injective_vertex t).ne ne)
  have root : node i∈zeros (D,E) := Multiset.mem_toFinset.mpr ((mem_roots pn).mpr
    (by simpa [IsRoot.def,sub_eq_zero] using eq))
  exact miss i (mem_union_right _ (mem_biUnion.mpr ⟨(D,E),mem_univ _,root⟩))

end
end TightJoints.SetTheory.Projected
