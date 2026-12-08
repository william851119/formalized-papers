import VertexMinor.OrderedPivot
import VertexMinor.QuadraticRank

namespace VertexMinor.Bipartite
open Matrix EvenDegeneracy.Random
open scoped Classical
noncomputable section
variable {I J : Type*}

/-- The row and column labels stay fixed. A step is legal precisely when the
current binary entry is one. -/
inductive Legal : Matrix I J Bit → List (I×J) → Prop
  | nil (A) : Legal A []
  | cons {A : Matrix I J Bit} {u v L} (one : A u v=1) (tail : Legal (schur A u v) L) :
      Legal A ((u,v)::L)

def after (A : Matrix I J Bit) (L : List (I×J)) :=
  L.foldl (fun B e=>schur B e.1 e.2) A

theorem Legal.append {A : Matrix I J Bit} {L S} (h : Legal A L) (k : Legal (after A L) S) :
    Legal A (L++S) := by
  induction h with
  | nil => exact k
  | cons e _ ih => exact Legal.cons e (ih k)

theorem Legal.row_off {A : Matrix I J Bit} {L} (h : Legal A L) (i : I) (row : ∀j,A i j=0) :
    i∉L.map Prod.fst := by
  induction h with
  | nil => simp
  | @cons A u v L one _ ih =>
    have ne : i≠u := fun eq=>by subst i; simp [row v] at one
    have zero (j) : schur A u v i j=0 := by simp [row]
    simpa [ne] using ih zero

theorem Legal.col_off {A : Matrix I J Bit} {L} (h : Legal A L) (j : J) (col : ∀i,A i j=0) :
    j∉L.map Prod.snd := by
  induction h with
  | nil => simp
  | @cons A u v L one _ ih =>
    have ne : j≠v := fun eq=>by subst j; simp [col u] at one
    have zero (i) : schur A u v i j=0 := by simp [col]
    simpa [ne] using ih zero

theorem Legal.disjoint {A : Matrix I J Bit} {L} (h : Legal A L) :
    (L.map Prod.fst).Nodup ∧ (L.map Prod.snd).Nodup := by
  induction h with
  | nil => simp
  | @cons A u v L one tail ih =>
    have u0 (j) : schur A u v u j=0 := by simp [one,CharTwo.add_self_eq_zero]
    have v0 (i) : schur A u v i v=0 := by simp [one,CharTwo.add_self_eq_zero]
    simp only [List.map_cons,List.nodup_cons]
    exact ⟨⟨tail.row_off u u0,ih.1⟩,⟨tail.col_off v v0,ih.2⟩⟩

/-- The Schur update differs from the original matrix by at most one rank. -/
theorem schur_rank [Fintype I] [Fintype J] (A : Matrix I J Bit) (u : I) (v : J) :
    A.rank≤(schur A u v).rank+1 := by
  let D := vecMulVec (A.col v) (A u)
  have eq : schur A u v+D=A := by
    apply Matrix.ext
    intro i j
    exact CharTwo.add_cancel_right (A i j) (A i v*A u j)
  have h := rank_add_bound (schur A u v) D
  rw [eq] at h
  exact h.trans (Nat.add_le_add_left (rank_vecMulVec_le _ _) _)

/-- Stop the successful pivot sequence at a prescribed length. -/
theorem pivots_of_le_rank [Fintype I] [Fintype J] (t : ℕ) (A : Matrix I J Bit) (room : t≤A.rank) :
    ∃ L, Legal A L ∧ L.length=t := by
  revert A
  induction t with
  | zero => exact fun B _=>⟨[],.nil _,rfl⟩
  | succ t ih =>
    intro B big
    have e : ∃i j,B i j=1 := by
      by_contra! no
      have z : B=0 := by apply Matrix.ext; intro i j; exact (bit_cases (B i j)).resolve_right (no i j)
      simp [z] at big
    obtain ⟨i,j,edge⟩ := e
    obtain ⟨L,hL,len⟩ := ih (schur B i j) (by have := schur_rank B i j; omega)
    exact ⟨(i,j)::L,.cons edge hL,by simp [len]⟩
/-- Rundström’s deterministic construction in the answer to Question 4.1. -/
theorem rank_pivots [Fintype I] [Fintype J] (A : Matrix I J Bit) :
    ∃ L, Legal A L ∧ L.length=A.rank := pivots_of_le_rank _ _ le_rfl
end
end VertexMinor.Bipartite
