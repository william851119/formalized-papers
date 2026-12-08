import VertexMinor.RankBorder
import Mathlib.FieldTheory.Finiteness

namespace VertexMinor.Rank
open Finset SimpleGraph Module Matrix
open scoped Classical
noncomputable section
variable {n : ℕ}

/-- Relabel the old vertices by their successors and give vertex zero the
neighbourhood described by the binary vector. -/
def extend (G : SimpleGraph (Fin n)) (w : Fin n → K) : SimpleGraph (Fin (n+1)) where
  Adj := Fin.cases (Fin.cases False (fun i => w i=1))
    (fun i => Fin.cases (w i=1) (fun j => G.Adj i j))
  symm := ⟨by
    intro i j
    refine Fin.cases ?_ (fun i => ?_) i <;>
      refine Fin.cases ?_ (fun j => ?_) j <;> first | exact id | exact G.adj_symm⟩
  loopless := ⟨by intro i; exact Fin.cases id (fun j => G.loopless.irrefl j) i⟩

private theorem bit_indicator (b : K) : (if b=1 then (1:K) else 0)=b := by
  have all : ∀ c : ZMod 2, (if c=1 then (1:ZMod 2) else 0)=c := by decide
  exact all b

def extendEquiv (n : ℕ) : SimpleGraph (Fin n) × (Fin n → K) ≃ SimpleGraph (Fin (n+1)) where
  toFun s := extend s.1 s.2
  invFun H := (H.comap Fin.succ, fun i => if H.Adj 0 i.succ then 1 else 0)
  left_inv := by
    rintro ⟨G,w⟩
    refine Prod.ext rfl (funext (fun i => ?_))
    dsimp only [Prod.fst,Prod.snd]
    simp only [show (extend G w).Adj 0 i.succ ↔ w i=1 from Iff.rfl, bit_indicator]
  right_inv H := by
    ext i j
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
    · simp
    · change (if H.Adj 0 j.succ then (1:K) else 0)=1 ↔ _
      simp
    · change (if H.Adj 0 i.succ then (1:K) else 0)=1 ↔ _
      simp [H.adj_comm 0 i.succ]
    · rfl

theorem extend_matrix (G : SimpleGraph (Fin n)) (w : Fin n → K) :
    (extend G w).adjMatrix K=bordered (G.adjMatrix K) w := by
  ext i j
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
  · simp [bordered,addColumn,Matrix.transpose_apply]
  · rw [adjMatrix_apply,if_congr (show (extend G w).Adj 0 j.succ ↔ w j=1 from Iff.rfl) rfl rfl]
    exact bit_indicator (w j)
  · rw [adjMatrix_apply,if_congr (show (extend G w).Adj i.succ 0 ↔ w i=1 from Iff.rfl) rfl rfl]
    exact bit_indicator (w i)
  · change (if G.Adj i j then (1:K) else 0)=(if G.Adj j i then 1 else 0)
    rw [G.adj_comm j i]

def columnSpace (G : SimpleGraph (Fin n)) := LinearMap.range (G.adjMatrix K).mulVecLin

theorem extend_rank (G : SimpleGraph (Fin n)) (w : Fin n → K) :
    graphRank (extend G w)=graphRank G + if w∈columnSpace G then 0 else 2 := by
  unfold graphRank
  have eq : (extend G w).adjMatrix K=bordered (G.adjMatrix K) w := extend_matrix G w
  rw [eq,rank_bordered]
  · rfl
  · exact G.isSymm_adjMatrix
  · exact alternating_adj G

theorem card_columnSpace (G : SimpleGraph (Fin n)) :
    Fintype.card (columnSpace G)=2^(graphRank G) := by
  rw [Module.card_eq_pow_finrank (K:=K),ZMod.card]
  rfl

end
end VertexMinor.Rank
