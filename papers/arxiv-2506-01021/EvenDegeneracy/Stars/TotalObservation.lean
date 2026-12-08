import EvenDegeneracy.Stars.PartialGraph

namespace EvenDegeneracy.Stars.Side
open Finset Random
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [LinearOrder V] {s N : ℕ} (D : Side V s N)

theorem remaining_succ (j : Fin N) :
    D.remaining (j.val+1)=(D.remaining j.val).erase (D.removed j) := by
  ext v
  simp only [mem_remaining,mem_erase]
  constructor
  · intro h
    exact ⟨(h j (by omega)).symm,fun i hi=>h i (by omega)⟩
  · rintro ⟨ne,h⟩ i hi
    by_cases eq : i=j
    · subst i; exact ne.symm
    · exact h i (by have : i.val≠j.val := fun he=>eq (Fin.ext he); omega)

theorem internal_step {S : Finset V} {v : V} (mem : v∈S) (x : Pair V→Bit) :
    parity x (internal S)=parity x (Stars.star v S)+parity x (internal (S.erase v)) := by
  have split : internal S = Stars.star v S ∪ internal (S.erase v) := by
    ext e
    simp only [internal,Stars.star,mem_edges,mem_row,mem_erase,mem_union]
    grind
  have disj : Disjoint (Stars.star v S) (internal (S.erase v)) := by
    apply disjoint_left.mpr
    intro e
    simp only [internal,Stars.star,mem_edges,mem_row,mem_erase]
    grind
  rw [split,parity_union x disj]

/-- Observation 5.6 on one side. The star of each removed center accounts
for exactly the edges erased at that move. -/
theorem observation5_6_side {x y : Pair V→Bit}
    (kept : parity x (internal D.kept)=parity y (internal D.kept))
    (queried : D.auxiliaryQueries x=D.auxiliaryQueries y) :
    (∑e,x e)=∑e,y e := by
  have step (k : ℕ) (h : k≤N) :
      parity x (internal (D.remaining (N-k)))=parity y (internal (D.remaining (N-k))) := by
    induction k with
    | zero => simpa [Side.kept] using kept
    | succ k ih =>
      let j : Fin N := ⟨N-(k+1),by omega⟩
      have succ : N-k=j.val+1 := by dsimp [j]; omega
      have old := ih (by omega)
      rw [succ,D.remaining_succ] at old
      have visited := (D.visit_removed j j).mpr ⟨rfl,le_rfl⟩
      have q := congrFun (congrFun queried (D.removed j)) ⟨j,visited⟩
      have mem : D.removed j ∈ D.remaining j.val := (D.removed_remaining j _).mpr le_rfl
      change parity x (internal (D.remaining j.val))=parity y (internal (D.remaining j.val))
      rw [internal_step mem x,internal_step mem y,old]
      exact congrArg (·+parity y (internal ((D.remaining j.val).erase (D.removed j)))) q
  have h := step N le_rfl
  have all : internal (D.remaining 0)=univ := by ext e; simp [internal]
  simpa only [Nat.sub_self,all,parity] using h

theorem total_of_raw (η : ℕ) {x y : Pair V→Bit} (raw : D.rawInfo η x=D.rawInfo η y) :
    (∑e,x e)=∑e,y e :=
  D.observation5_6_side (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj raw).1).2).2
    (Prod.mk.inj (Prod.mk.inj raw).2).2

end
end EvenDegeneracy.Stars.Side
