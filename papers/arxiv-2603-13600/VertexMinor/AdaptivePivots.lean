import VertexMinor.AdaptiveDiagonal
import VertexMinor.RectangularKernel

namespace VertexMinor.Bipartite
open Finset Matrix EvenDegeneracy.Random
open scoped Classical
noncomputable section
variable {r : ℕ}

abbrev diagonalPairs (L : List (Fin r)) := L.map fun i=>(i,i)

/-- Inspect candidate pairs in increasing order. The second component records the
Schur corrections together with the initial matrix before its random diagonal is added. -/
def process (B : Sq r) (J : Finset (Fin r)) (x : Diag r) : ℕ → List (Fin r) × Sq r
  | 0 => ([],B)
  | n+1 =>
    let prev := process B J x n
    if hi : n < r then
      let i : Fin r := ⟨n,hi⟩
      let A := prev.2 + diagonal x
      if i∈J ∧ A i i=1 then (prev.1++[i],prev.2+vecMulVec (A.col i) (A i)) else prev
    else prev

theorem process_correct (B : Sq r) (J : Finset (Fin r)) (x : Diag r) (n : ℕ) :
    Legal (B+diagonal x) (diagonalPairs (process B J x n).1) ∧
    after (B+diagonal x) (diagonalPairs (process B J x n).1) = (process B J x n).2+diagonal x := by
  induction n with
  | zero => exact ⟨.nil _,rfl⟩
  | succ n ih =>
    obtain ⟨legal,eq⟩ := ih
    rw [process]
    dsimp only
    split
    · rename_i hi
      split
      · rename_i yes
        let i : Fin r := ⟨n,hi⟩
        simp only [diagonalPairs,List.map_append,List.map_cons,List.map_nil]
        constructor
        · apply legal.append
          rw [eq]
          exact Legal.cons yes.2 (.nil _)
        · rw [after,List.foldl_append]
          change schur (after (B+diagonal x) (diagonalPairs (process B J x n).1)) i i=_
          rw [eq]
          ext a b
          simp [schur,i,add_comm,add_left_comm]
      · exact ⟨legal,eq⟩
    · exact ⟨legal,eq⟩

theorem process_past (B : Sq r) (J : Finset (Fin r)) (x y : Diag r) (n : ℕ)
    (agree : ∀ i : Fin r, i.val < n → x i=y i) : process B J x n=process B J y n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have prev := ih (fun i lt=>agree i (by omega))
    rw [process,process,prev]
    dsimp only
    split
    · rename_i hi
      let i : Fin r := ⟨n,hi⟩
      let C := (process B J y n).2
      have same : x i=y i := agree i (Nat.lt_succ_self n)
      have row : (C+diagonal x) i=(C+diagonal y) i := by
        funext j
        by_cases h : i=j
        · subst j; simp [same]
        · simp [diagonal_apply_ne _ h]
      have col : (C+diagonal x).col i=(C+diagonal y).col i := by
        funext j
        by_cases h : j=i
        · subst j; simp [Matrix.col,same]
        · simp [Matrix.col,diagonal_apply_ne _ h]
      change (if i∈J ∧ (C+diagonal x) i i=1 then (_,C+vecMulVec ((C+diagonal x).col i) ((C+diagonal x) i))
        else _)=(if i∈J ∧ (C+diagonal y) i i=1 then (_,C+vecMulVec ((C+diagonal y).col i) ((C+diagonal y) i))
        else _)
      rw [row,col]
    · rfl

def offset (B : Sq r) (J : Finset (Fin r)) (x : Diag r) (i : Fin r) : Bit :=
  (process B J x i.val).2 i i

theorem offset_past (B : Sq r) (J : Finset (Fin r)) : Past (offset B J) := by
  intro i x y prior
  exact congrArg (fun z : List (Fin r) × Sq r=>z.2 i i) (process_past B J x y i.val prior)

theorem process_mem (B : Sq r) (J : Finset (Fin r)) (x : Diag r) (n : ℕ) (i : Fin r) :
    i∈(process B J x n).1 ↔ i.val < n ∧ i∈successes J (offset B J) x := by
  induction n with
  | zero => simp [process]
  | succ n ih =>
    rw [process]
    dsimp only
    split
    · rename_i hi
      let j : Fin r := ⟨n,hi⟩
      have hit : (j∈J ∧ ((process B J x n).2+diagonal x) j j=1) ↔ j∈successes J (offset B J) x := by
        simp [successes,offset,j,add_comm]
      change i∈(if j∈J ∧ ((process B J x n).2+diagonal x) j j=1 then (_,_) else (process B J x n)).1 ↔ _
      split
      · rename_i yes
        simp only [List.mem_append,List.mem_singleton,ih]
        constructor
        · rintro (⟨h,g⟩|rfl)
          · exact ⟨by omega,g⟩
          · exact ⟨Nat.lt_succ_self n,hit.mp yes⟩
        · rintro ⟨lt,g⟩
          by_cases h : i.val=n
          · exact Or.inr (Fin.ext h)
          · exact Or.inl ⟨by omega,g⟩
      · rename_i no
        rw [ih]
        refine and_congr_left fun g=>⟨fun lt=>by omega,fun lt=>?_⟩
        have ne : i.val≠n := fun h=>no (hit.mpr ((Fin.ext h : i=j) ▸ g))
        omega
    · rw [ih]
      have := i.isLt
      exact and_congr_left fun _=>by omega

def order (B : Sq r) (J : Finset (Fin r)) (x : Diag r) := (process B J x r).1

theorem order_support (B : Sq r) (J : Finset (Fin r)) (x : Diag r) :
    (order B J x).toFinset=successes J (offset B J) x := by
  ext i
  simp [order,process_mem,i.isLt]

theorem order_legal (B : Sq r) (J : Finset (Fin r)) (x : Diag r) :
    Legal (B+diagonal x) (diagonalPairs (order B J x)) := (process_correct B J x r).1

end
end VertexMinor.Bipartite
