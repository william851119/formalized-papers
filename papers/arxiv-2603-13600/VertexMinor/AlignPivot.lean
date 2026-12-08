import VertexMinor.AlignStep
import VertexMinor.BipartiteRestriction

namespace VertexMinor.Bipartite.Align
open Matrix EvenDegeneracy.Random Kernel
open scoped Classical
noncomputable section
variable {I J U T L R : Type*}

def crossMap (l : U ↪ I) (r : T ↪ J) : U ⊕ T ↪ I ⊕ J := l.sumMap r

theorem restrict_matrix (A : Mat I J) (l : U ↪ I) (r : T ↪ J) :
    (ofMatrix A).restrict (crossMap l r)=ofMatrix (A.submatrix l r) := by
  apply Ordered.ext
  · ext (i|j) (u|v) <;> rfl
  · ext (i|j) <;> simp [Ordered.restrict,crossMap,ofMatrix]

theorem reindex_minor (A : Mat I J) (e : I ≃ U) (f : J ≃ T) :
    (ofMatrix A).MinorOn (crossMap e.symm.toEmbedding f.symm.toEmbedding)
      (ofMatrix (Matrix.reindex e f A)) := ⟨_,.refl,restrict_matrix ..⟩

def keepTarget : Option I ⊕ J ↪ Option I ⊕ Option J where
  toFun
    | .inl none => .inr none
    | .inl (some i) => .inl (some i)
    | .inr j => .inr (some j)
  inj' := by rintro ((_ | i) | j) ((_ | u) | v) eq <;> simp_all

theorem ordered_matrix (G : Ordered (I⊕J)) (A : Mat I J)
    (side : G.left=Set.range Sum.inl)
    (edge : ∀ i j, G.graph.Adj (.inl i) (.inr j) ↔ A i j=1) :
    G=ofMatrix A := by
  apply Ordered.ext _ side
  ext x y
  cases x with
  | inl i =>
    cases y with
    | inl u =>
      change _ ↔ False
      rw [iff_false]
      intro h
      have bad := G.cross h
      simp [side] at bad
    | inr j => exact edge i j
  | inr j =>
    cases y with
    | inr v =>
      change _ ↔ False
      rw [iff_false]
      intro h
      have bad := G.cross h
      simp [side] at bad
    | inl i => rw [G.graph.adj_comm]; exact edge i j

theorem cross_bit (A : Mat I J) (i : I) (j : J) :
    of_adj (ofMatrix A).graph (.inl i) (.inr j)=A i j := by
  rw [of_adj]
  simp only [ofMatrix_adj]
  rcases bit_cases (A i j) with h|h <;> simp [h]

theorem move_minor (A : Mat (Option I) (Option J)) (hit : A none none=1) :
    (ofMatrix A).MinorOn keepTarget (ofMatrix (move A)) := by
  let u : Option I ⊕ Option J := .inl none
  let v : Option I ⊕ Option J := .inr none
  have h : (ofMatrix A).graph.Adj u v := hit
  refine ⟨_,Ordered.Pivots.single _ u v h,ordered_matrix _ _ ?_ ?_⟩
  · ext x
    rcases x with (_|i)|j <;>
      simp [Ordered.restrict,Ordered.pivot,Ordered.exchanged,keepTarget,ofMatrix,u,v]
  intro i j
  cases i with
  | none => exact pivot_right (x:=.inr (some j)) h (by simp [u]) (by simp [v])
  | some i =>
    let x : Option I ⊕ Option J := .inl (some i)
    let y : Option I ⊕ Option J := .inr (some j)
    have formula := pivot_outside h (x:=x) (y:=y) (by simp [x,u]) (by simp [x,v])
      (by simp [y,u]) (by simp [y,v]) (by simp [x,y])
    have yu : of_adj (ofMatrix A).graph y u=A none (some j) := by
      rw [of_adj,(ofMatrix A).graph.adj_comm,←of_adj]
      exact cross_bit ..
    have xu : of_adj (ofMatrix A).graph x u=0 := if_neg id
    rw [xu,zero_mul,add_zero,cross_bit A (some i) (some j),cross_bit A (some i) none,yu] at formula
    change (Bipartite.pivot (ofMatrix A).graph u v).Adj x y ↔
      A (some i) (some j)+A (some i) none*A none (some j)=1
    rw [←formula]
    simp [of_adj]

def failIn (m t : ℕ) (L R : Type*) :
    Idx m L ⊕ Idx (t+1) R ↪ Idx (m+1) L ⊕ Idx (t+1) R :=
  crossMap (Function.Embedding.some.trans (pop m L).symm.toEmbedding) (Function.Embedding.refl _)

theorem failure_minor (m t : ℕ) (A : Mat (Idx (m+1) L) (Idx (t+1) R)) :
    (ofMatrix A).MinorOn (failIn m t L R) (ofMatrix (failureData m t L R A).2.2) := by
  refine ⟨_,.refl,(restrict_matrix ..).trans ?_⟩
  congr 1
  ext x y
  change A _ y=A _ ((pop t R).symm (pop t R y))
  rw [Equiv.symm_apply_apply]
  rfl

def successIn (m t : ℕ) (L R : Type*) :
    Idx m (Option L) ⊕ Idx t R ↪ Idx (m+1) L ⊕ Idx (t+1) R :=
  (crossMap (joined m L).toEmbedding (Function.Embedding.refl _)).trans
    (keepTarget.trans (crossMap (pop m L).symm.toEmbedding (pop t R).symm.toEmbedding))

theorem success_minor (m t : ℕ) (A : Mat (Idx (m+1) L) (Idx (t+1) R))
    (hit : A (.inl 0) (.inl 0)=1) :
    (ofMatrix A).MinorOn (successIn m t L R) (ofMatrix (successData m t L R A).2.2) := by
  let A' := Matrix.reindex (pop m L) (pop t R) A
  have h₁ := reindex_minor A (pop m L) (pop t R)
  have h₂ := move_minor A' hit
  have h₃ := reindex_minor (move A') (joined m L).symm (Equiv.refl _)
  exact (h₁.trans h₂).trans h₃

end
end VertexMinor.Bipartite.Align
